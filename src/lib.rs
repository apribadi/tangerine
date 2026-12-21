#![no_std]
#![doc = include_str!("../README.md")]

pub use crate::map::IntMap;
pub use crate::set::IntSet;

pub mod key;
pub mod map;
pub mod set;

mod hash;
mod invert_mul;
mod word;

extern crate alloc;
