fn answer() -> u32 {
    42
}

#[cfg(test)]
mod tests {
    #[test]
    fn plain() {
        assert!(super::answer() == 42);
    }

    #[test]
    #[should_panic]
    fn panics() {
        panic!()
    }

    #[test]
    #[ignore]
    fn ignored() {}
}
