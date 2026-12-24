# 6-DOF Extended Kalman Filter (EKF) Sensor Fusion Benchmark (`kalman_ekf`)

Deterministic, bit-for-bit IEEE-754 parity-verified C99 vs. Pure-Zed (`PortCaps = []`) benchmark implementing a 6-state nonlinear Extended Kalman Filter fusing noisy IMU acceleration measurements with nonlinear 3-DOF radar observations.

## Algorithm & Mathematical Model

### State Vector ($n = 6$)
$$x = [p_x,\; p_y,\; v_x,\; v_y,\; b_x,\; b_y]^T$$
- $(p_x, p_y)$: 2D position (m)
- $(v_x, v_y)$: 2D velocity (m/s)
- $(b_x, b_y)$: IMU accelerometer biases (m/s$^2$)

### Nonlinear Process Model & $6 \times 6$ Jacobian Propagation
With fixed timestep $\Delta t = 0.02\text{ s}$, quadratic aerodynamic drag $c_d = 0.015$ ($\epsilon_v = 10^{-6}$), and first-order Gauss-Markov bias decay $\lambda_b = 0.005$:
- Effective acceleration: $a = (u - b) - c_d \, v \, \sqrt{\|v\|^2 + \epsilon_v}$
- Kinematics: $p' = p + v \Delta t + \tfrac{1}{2} a \Delta t^2$, $v' = v + a \Delta t$, $b' = (1 - \lambda_b \Delta t) b$
- Analytical $6 \times 6$ state-dependent process Jacobian $F = \partial f / \partial x$
- Covariance prediction: $P^- = \operatorname{sym}(F P F^T + Q)$ with $Q = \operatorname{diag}(10^{-4}, 10^{-4}, 4 \times 10^{-3}, 4 \times 10^{-3}, 2 \times 10^{-5}, 2 \times 10^{-5})$

### Nonlinear 3-DOF Measurement Model, $3 \times 3$ Cholesky Inversion & Joseph-Form Update
Relative to a fixed radar beacon at $(-12.0, -8.0)$ with $dx = p_x + 12$, $dy = p_y + 8$, $r = \sqrt{dx^2 + dy^2 + 10^{-6}}$:
1. Range: $h_0(x) = r$ ($\sigma_r = 0.25\text{ m}$)
2. Bearing: $h_1(x) = \operatorname{atan2}(dy, dx)$ with innovation wrapped to $[-\pi, \pi]$ ($\sigma_\theta = 0.015\text{ rad}$)
3. Doppler range-rate: $h_2(x) = (dx \, v_x + dy \, v_y) / r$ ($\sigma_{\dot{r}} = 0.12\text{ m/s}$)

Measurement update at every step:
1. Evaluate analytical $3 \times 6$ measurement Jacobian $H = \partial h / \partial x$ at $x^-$.
2. Form innovation covariance $S = H P^- H^T + R \in \mathbb{R}^{3 \times 3}$, $R = \operatorname{diag}(0.0625, 0.000225, 0.0144)$.
3. Compute $S = L L^T$ via $3 \times 3$ Cholesky factorization, invert $L$ by forward substitution, and form $S^{-1} = (L^{-1})^T L^{-1}$.
4. Compute Kalman gain $K = P^- H^T S^{-1} \in \mathbb{R}^{6 \times 3}$ and update $x^+ = x^- + K y$.
5. Stabilized Joseph-form covariance update: $A = I_6 - K H$, $P^+ = \operatorname{sym}(A P^- A^T + K R K^T)$.

### Deterministic Arithmetic & Checksums
Both C99 (`-ffp-contract=off`, zero `-lm`) and Pure-Zed implement identical pure-arithmetic `newton_sqrt`, `poly_sin`, `poly_cos`, `poly_atan2`, and 31-bit LCG pseudo-Gaussian noise, guaranteeing exact bit-for-bit IEEE-754 parity across every step. Output reports:
- `state_fnv64`: 64-bit FNV-1a checksum over the IEEE-754 bit patterns of the final 6-element state vector $x$
- `cov_fnv64`: 64-bit FNV-1a checksum over the IEEE-754 bit patterns of the final $6 \times 6$ covariance matrix $P$
- `trace_fnv64`: running 64-bit FNV-1a checksum updated at every step with $(x_0, x_1, P_{0,0}, P_{2,2}, P_{4,4})$
- `pos_rmse_e6`, `vel_rmse_e6`, `bias_rmse_e6`: RMSE vs. synthetic ground truth ($\times 10^6$)

## Input Parameters (`1x` and `8x` Scales)

| Scale | CLI Argument (`steps`) | Simulated Time | Complexity |
| :--- | :---: | :---: | :---: |
| `1x` (default) | `2000` | `40.0 s` | $O(N)$ |
| `8x` | `16000` | `320.0 s` | $O(N)$ |

## Build & Verify Commands

```sh
# C99 reference (zero -lm, zero warnings)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/simulation/kalman_ekf.c -o /tmp/kalman_ekf_c

# Pure-Zed native AOT via emit-obj + rt_shim.c + main_shim.c
<zedc> check benchmarks/c_vs_zed/simulation/kalman_ekf.zed
<zedc> emit-obj benchmarks/c_vs_zed/simulation/kalman_ekf.zed /tmp/kalman_ekf.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 -no-pie -fno-strict-aliasing /tmp/kalman_ekf.o /tmp/rt_shim.o /tmp/main_shim.c -o /tmp/kalman_ekf_zed

# Bit-exact parity & Perceus zero-leak verification
/tmp/kalman_ekf_c 2000 > /tmp/c_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/kalman_ekf_zed 2000 > /tmp/z_1x.out
diff -u /tmp/c_1x.out /tmp/z_1x.out

/tmp/kalman_ekf_c 16000 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/kalman_ekf_zed 16000 > /tmp/z_8x.out
diff -u /tmp/c_8x.out /tmp/z_8x.out
```

## Checksum Parity & Verification Log

### `1x` Scale (`steps = 2000`)
```text
bench=kalman_ekf dof=6 meas=3 steps=2000
result state_fnv64=2370f41ba15f8e1e cov_fnv64=f4502d2568fb6e5e trace_fnv64=1b73bada04d496a1 pos_rmse_e6=107371 vel_rmse_e6=188822 bias_rmse_e6=57801
```
- C99 stdout SHA-256: `7bd93d88c4bd63a66569fa6c59d932ae8ac5769eb9bdd431818747d440a593a7`
- Pure-Zed stdout SHA-256: `7bd93d88c4bd63a66569fa6c59d932ae8ac5769eb9bdd431818747d440a593a7`
- Status: **EXACT BIT-IDENTICAL MATCH** (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps)

### `8x` Scale (`steps = 16000`)
```text
bench=kalman_ekf dof=6 meas=3 steps=16000
result state_fnv64=1fa1fcafc711f9a8 cov_fnv64=8f1ee8b29b9adc96 trace_fnv64=3c8217acf32e28d0 pos_rmse_e6=102022 vel_rmse_e6=167167 bias_rmse_e6=24296
```
- C99 stdout SHA-256: `b78bfe0841d2b12e1f894696d07a142f93b6e7d7e9451d3977e5fe2dfd84e35e`
- Pure-Zed stdout SHA-256: `b78bfe0841d2b12e1f894696d07a142f93b6e7d7e9451d3977e5fe2dfd84e35e`
- Status: **EXACT BIT-IDENTICAL MATCH** (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps)

### Hygiene & Scaling Summary
- `kalman_ekf.zed`: `494` LOC (`<= 500`), max line width `<= 110` cols (`0` violations), max fn `67` LOC (`<= 80`), `PortCaps = []`, `fmt` idempotent
- Wall-clock median (5 runs): C99 `5.913 ms` (`1x`) -> `42.238 ms` (`8x`, `7.14x`); Pure-Zed `31.112 ms` (`1x`) -> `244.600 ms` (`8x`, `7.86x`)
