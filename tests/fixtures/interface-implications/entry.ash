import api (use_measure, use_measure_and_size, impl Measure, impl Size, impl Label)

main : Unit -> ((Int, Int, String), Int)
main () = (use_measure 41, use_measure_and_size 41)
