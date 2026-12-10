#![no_std]

pub fn budget_remaining(budget: u32, spent: u32) -> u32 {
    if budget >= spent {
        budget - spent
    } else {
        0
    }
}
