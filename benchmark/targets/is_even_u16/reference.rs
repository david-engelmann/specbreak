#![no_std]

pub fn is_even(x: u16) -> bool {
    (x & 1) == 0
}
