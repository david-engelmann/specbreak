#![no_std]

pub fn stage_next(stage: u8, pulled: u8) -> u8 {
    if pulled != 0 && stage < 10 {
        stage + 1
    } else {
        stage
    }
}
