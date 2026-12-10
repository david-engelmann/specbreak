#![no_std]

pub fn max(a: u8, b: u8) -> u8 {
    if b > a { b } else { a }
}
