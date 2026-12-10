use serde::{Deserialize, Serialize};

use crate::protocol::{format_usd, BadgeInfo, SearchMode, Verdict};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ShieldsEndpoint {
    pub schema_version: u8,
    pub label: String,
    pub message: String,
    pub color: String,
    pub is_error: bool,
}

pub fn build_badge_info(verdict: Verdict, search_mode: SearchMode, usd: f64) -> BadgeInfo {
    match verdict {
        Verdict::Broken => BadgeInfo {
            label: "specbreak".to_owned(),
            message: format!("broken at {}", format_usd(usd)),
            color: "red".to_owned(),
            is_error: true,
        },
        Verdict::Unbroken => {
            let suffix = if search_mode == SearchMode::Sampled {
                " (sampled)"
            } else {
                ""
            };
            BadgeInfo {
                label: "specbreak".to_owned(),
                message: format!("unbroken to {}{suffix}", format_usd(usd)),
                color: "brightgreen".to_owned(),
                is_error: false,
            }
        }
        Verdict::SpecRejected | Verdict::BreakerRejected | Verdict::JudgeUnavailable => BadgeInfo {
            label: "specbreak".to_owned(),
            message: verdict.as_str().replace('_', " "),
            color: "lightgrey".to_owned(),
            is_error: true,
        },
    }
}

pub fn to_shields_endpoint(badge: &BadgeInfo) -> ShieldsEndpoint {
    ShieldsEndpoint {
        schema_version: 1,
        label: badge.label.clone(),
        message: badge.message.clone(),
        color: badge.color.clone(),
        is_error: badge.is_error,
    }
}

fn color_hex(color: &str) -> &'static str {
    match color {
        "brightgreen" | "green" => "#4c1",
        "red" => "#e05d44",
        "lightgrey" | "grey" => "#9f9f9f",
        _ => "#007ec6",
    }
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// Render an offline shields-style flat SVG badge.
pub fn render_svg(badge: &BadgeInfo) -> String {
    let label_width = badge.label.len() * 7 + 14;
    let msg_width = badge.message.len() * 7 + 16;
    let total_width = label_width + msg_width;
    let label_x = (label_width as f64 / 2.0) * 10.0;
    let msg_x = (label_width as f64 + msg_width as f64 / 2.0) * 10.0;
    let label_text_len = (label_width.saturating_sub(10)) * 10;
    let msg_text_len = (msg_width.saturating_sub(10)) * 10;
    let fill = color_hex(&badge.color);
    let label_esc = xml_escape(&badge.label);
    let msg_esc = xml_escape(&badge.message);

    format!(
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="{total_width}" height="20" role="img" aria-label="{label_esc}: {msg_esc}">
  <title>{label_esc}: {msg_esc}</title>
  <linearGradient id="s" x2="0" y2="100%">
    <stop offset="0" stop-color="#bbb" stop-opacity=".1"/>
    <stop offset="1" stop-opacity=".1"/>
  </linearGradient>
  <clipPath id="r">
    <rect width="{total_width}" height="20" rx="3" fill="#fff"/>
  </clipPath>
  <g clip-path="url(#r)">
    <rect width="{label_width}" height="20" fill="#555"/>
    <rect x="{label_width}" width="{msg_width}" height="20" fill="{fill}"/>
    <rect width="{total_width}" height="20" fill="url(#s)"/>
  </g>
  <g fill="#fff" text-anchor="middle" font-family="Verdana,Geneva,DejaVu Sans,sans-serif" text-rendering="geometricPrecision" font-size="110">
    <text aria-hidden="true" x="{label_x}" y="150" fill="#010101" fill-opacity=".3" transform="scale(.1)" textLength="{label_text_len}">{label_esc}</text>
    <text x="{label_x}" y="140" transform="scale(.1)" fill="#fff" textLength="{label_text_len}">{label_esc}</text>
    <text aria-hidden="true" x="{msg_x}" y="150" fill="#010101" fill-opacity=".3" transform="scale(.1)" textLength="{msg_text_len}">{msg_esc}</text>
    <text x="{msg_x}" y="140" transform="scale(.1)" fill="#fff" textLength="{msg_text_len}">{msg_esc}</text>
  </g>
</svg>
"##
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_badge_texts() {
        let b1 = build_badge_info(Verdict::Unbroken, SearchMode::Exhaustive, 50.0);
        assert_eq!(
            format!("{} | {}", b1.label, b1.message),
            "specbreak | unbroken to $50"
        );
        assert_eq!(b1.color, "brightgreen");

        let b2 = build_badge_info(Verdict::Unbroken, SearchMode::Sampled, 50.0);
        assert_eq!(
            format!("{} | {}", b2.label, b2.message),
            "specbreak | unbroken to $50 (sampled)"
        );

        let b3 = build_badge_info(Verdict::Broken, SearchMode::Exhaustive, 3.12);
        assert_eq!(
            format!("{} | {}", b3.label, b3.message),
            "specbreak | broken at $3.12"
        );
        assert_eq!(b3.color, "red");

        let svg = render_svg(&b3);
        assert!(svg.contains("<svg"));
        assert!(svg.contains("broken at $3.12"));
    }
}
