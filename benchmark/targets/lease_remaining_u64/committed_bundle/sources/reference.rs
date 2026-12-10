#![no_std]

pub fn lease_remaining(deadline: u64, now: u64) -> u64 {
    if deadline >= now {
        deadline - now
    } else {
        0
    }
}
