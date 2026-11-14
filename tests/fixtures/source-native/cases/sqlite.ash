import @builtin.foreign as F
import sqlite as SQLite

is_present : F.Address -> Bool
is_present address = match F.is_null address {
    true => false
    false => true
}

main : Unit -> (Bool, Bool, Bool, Bool) ! {SQLite.Libversion, SQLite.Sourceid}
main () = {
    let version = SQLite.libversion ()
    let sourceid = SQLite.sourceid ()
    let version_again = SQLite.libversion ()
    let sourceid_again = SQLite.sourceid ()
    (is_present version, is_present sourceid, F.equal (version, version_again), F.equal (sourceid, sourceid_again))
}
