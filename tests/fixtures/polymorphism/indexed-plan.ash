pub index event Read
pub index event Close
index event Secret
pub opaque type Plan<T : Trace> = Plan(Int)
pub example : Unit -> Plan<[Read, Close]>
example () = Plan(17)
pub stripRead<T : Trace> : Plan<[Read] ++ T> -> Plan<T>
stripRead (Plan(number)) = Plan(number)
pub split<S : Trace, T : Trace> : Plan<S ++ T> -> (Plan<S>, Plan<T>)
split (Plan(number)) = (Plan(number), Plan(number))
pub value<T : Trace> : Plan<T> -> Int
value (Plan(number)) = number
pub makeSecret : Unit -> Plan<[Secret]>
makeSecret () = Plan(23)
pub consumeSecret : Plan<[Secret]> -> Int
consumeSecret (Plan(number)) = number
