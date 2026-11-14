mod support;

#[test]
fn generic_row_forwarding_accepts_an_empty_effect_row() {
    let evaluation = support::run_module(
        "generic-empty-row",
        concat!(
            "relay<R : EffectRow, T> : (Unit -> T ! {| R}) -> T ! {| R}\n",
            "relay f = f ()\n",
            "main : Unit -> Bool\nmain () = relay (fn(ignored) {\ntrue\n})\n",
        ),
    )
    .unwrap();
    assert_eq!(evaluation.value().to_string(), "true");
}

#[test]
fn generic_method_row_forwarding_accepts_an_empty_effect_row() {
    let evaluation = support::run_module(
        "generic-method-empty-row",
        concat!(
            "relay<R : EffectRow, T> : ((Unit -> T ! {| R}) @ {support(T)}) -> T ! {| R}\n",
            "relay f = f ()\n",
            "interface Read<A> {\nread<T> : (A, T) -> T\n}\n",
            "impl Read<Int> {\nread (ignored, extra) = relay (fn(ignored) {\nextra\n})\n}\n",
            "main : Unit -> Bool\nmain () = read (0, true)\n",
        ),
    )
    .unwrap();
    assert_eq!(evaluation.value().to_string(), "true");
}
