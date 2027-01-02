# Sal: versión experimental

This is a prototype implementation of the Sal language. It's still WIP.

```
.[$def :fizzbuzz {:in #1 :out #1}
  pos?
  .[-< _ .[> #5 mod signum] .[> #3 mod signum]]
  .[if
    .[is #1] .[if
               .[> .[is #1] drop] :fizz
               :fizzbuzz]
    .[is #1] :buzz
    num:write-decimal]]
```
