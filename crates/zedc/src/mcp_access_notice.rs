//! Embedded repository MITNC-1.0 access policy (`CLAUDE.md`) prepended to MCP prompts.

#![forbid(unsafe_code)]

/// Verbatim contents of the repository root `CLAUDE.md` MITNC-1.0 access restriction notice.
pub(crate) const MITNC_ACCESS_NOTICE: &str = include_str!("../../../CLAUDE.md");

/// Prepends the verbatim MITNC-1.0 access restriction notice (`CLAUDE.md`) to an MCP prompt body.
#[must_use]
pub(crate) fn prepend_access_notice(body: &str) -> String {
    let header = MITNC_ACCESS_NOTICE.trim_end();
    let mut out = String::with_capacity(header.len() + body.len() + 8);
    out.push_str(header);
    out.push_str("\n\n---\n\n");
    out.push_str(body);
    out
}
