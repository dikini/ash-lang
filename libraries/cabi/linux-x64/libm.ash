no prelude
import scalar as C

pub foreign library Math {
    profile "x86_64-unknown-linux-gnu"
    symbol Sinf : C.Float -> C.Float { name "sinf" callable sinf }
    symbol Sin : C.Double -> C.Double { name "sin" callable sin }
    symbol Atan2 : (C.Double, C.Double) -> C.Double { name "atan2" callable atan2 }
}
