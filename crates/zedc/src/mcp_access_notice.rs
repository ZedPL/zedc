//! Embedded repository `CLAUDE.md` access notice prepended to MCP prompts.

#![forbid(unsafe_code)]

/// Verbatim contents of the repository root `CLAUDE.md` access notice.
pub(crate) const CLAUDE_ACCESS_NOTICE: &str = include_str!("../../../CLAUDE.md");

/// Prepends the verbatim repository `CLAUDE.md` access notice to an MCP prompt body.
#[must_use]
pub(crate) fn prepend_access_notice(body: &str) -> String {
    let header = CLAUDE_ACCESS_NOTICE.trim_end();
    let mut out = String::with_capacity(header.len() + body.len() + 8);
    out.push_str(header);
    out.push_str("\n\n---\n\n");
    out.push_str(body);
    out
}
