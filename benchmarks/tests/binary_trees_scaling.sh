#!/usr/bin/env bash
# Check the compiled C and Zed programs using the PMU runner's workload arguments.
set -eu
if [[ $# != 2 ]]; then
    echo "usage: $0 C_BINARY ZED_BINARY" >&2
    exit 2
fi
for threads in 1 2; do
    export ZED_THREADS=$threads
    export ZED_S1_VERIFY_LIVE_ZERO=1
    for scale in 1 8; do
        c_output=$("$1" "$scale")
        zed_output=$("$2" "$scale")
        expected_nodes=$((14592688 * scale))
        if [[ "$c_output" != "$zed_output" || "$zed_output" != *" NODES=$expected_nodes "* ]]; then
            echo "threads=$threads scale=$scale expected nodes=$expected_nodes" >&2
            echo "C: $c_output" >&2
            echo "Zed: $zed_output" >&2
            exit 1
        fi
    done
done
