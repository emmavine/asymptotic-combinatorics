# Numerical checks

These programs belong to the paper [The number of simple designs of polynomial index](../article/design-enumeration.pdf).
No proof depends on them. The times are those of one small computer.

| File | Content | Time |
| --- | --- | --- |
| `verify.py` | Table 2 and the other numbers of the section on small orders, the lemmas on the incidence lattice in small cases, and the diagrams of Table 1 | 20 s |
| `count.cpp` | Exact numbers of simple triple systems, one point removed at a time | under 30 s for every row of Table 2 except (11,3) |
| `count_parts.cpp` | The same numbers for $\lambda\le3$ and $n\le11$, by a second method and in parts | (11,3): 40 parts of 20 to 60 s |

```sh
python verify.py                                        # Python 3.10 or later, standard library only
g++ -O2 -o count count.cpp
./count 10 4                                            # n and lambda; prints D=21795478264980
g++ -O2 -fopenmp -o count_parts count_parts.cpp
./count_parts 9 3 0 1                                   # prints 108001320
for i in $(seq 0 39); do ./count_parts 11 3 $i 40; done # the 40 numbers add up to 280957383636955200
```

`verify.py` recomputes the exact numbers for $(n,\lambda)=(6,2),(7,1),(7,2),(9,1),(9,2)$. The five larger ones are stored in it:
those for (9,3), (10,2), (10,4) and (12,2) come from `count.cpp`, the one for (11,3) from `count_parts.cpp`.
