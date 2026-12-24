Programs for the paper "The minimum cost of a random multi-index assignment".

  check.py     interval-arithmetic check of the numbers used or quoted in the
               paper (single evaluations of closed formulas); output in
               check_output.txt
  cavity.py    cavity-method predictions (grid method); NOT part of any proof;
               output in cavity_output.txt

Requirements: Python 3 with mpmath (used version: 1.3.0); numpy for cavity.py.
No random numbers.

    python check.py  > check_output.txt
    python cavity.py > cavity_output.txt
