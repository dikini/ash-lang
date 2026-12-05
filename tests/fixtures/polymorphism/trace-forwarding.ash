index event Read
type Plan<T : Trace> = Plan(Int)

double<T : Trace> : Plan<T> -> Plan<T ++ T>
double (Plan(number)) = Plan(number)

finish<T : Trace> : Plan<T> -> Int
finish (Plan(number)) = number

step3<T : Trace> : Plan<T> -> Int
step3 plan = finish(double(plan))

step2<T : Trace> : Plan<T> -> Int
step2 plan = step3(double(plan))

step1<T : Trace> : Plan<T> -> Int
step1 plan = step2(double(plan))

step0<T : Trace> : Plan<T> -> Int
step0 plan = step1(double(plan))

seed : Unit -> Plan<[Read]>
seed () = Plan(42)

main : Unit -> Int
main () = step0(seed(()))
