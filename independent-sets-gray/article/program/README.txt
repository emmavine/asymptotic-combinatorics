Programs for the paper "Gray codes for independent sets in graphs of bounded degree".

  check.py          (about 1 second; output in check_output.txt)
      1. builds the explicit graph H_114 of Section 3 and counts its independent
         sets by size difference and parity (Proposition 3.3);
      2. checks the three rational inequalities of Lemma 4.4;
      3. checks the numerical conditions m >= 300000 and m >= 258578
         (Theorem A and the comment that follows it).
      Integer and rational arithmetic only; floating point is used only to
      display rounded values. No random numbers.

  small_graphs.py   (about 6 seconds; output in small_graphs_output.txt)
      Section 11, question 3: tests the parity criterion for all bipartite graphs
      with at most 10 vertices, up to isomorphism. "found" means that a Hamilton
      cycle (if s = 0) or path (if s = 1 or -1) of the graph of independent sets
      was found and checked step by step; "not required" means |s| > 1. The
      search uses random numbers with a fixed seed. No graph is left undecided,
      and K_1 is the only exception (s = 0, but no cycle). The numbers of graphs agree with the
      sequence A033995 of the OEIS (1, 2, 3, 7, 13, 35, 88, 303, 1119, 5479).
      This search is not used in any proof.

Requirements: Python 3.10 or later, standard library only. The times were
measured on a personal computer.

    python check.py > check_output.txt
    python small_graphs.py > small_graphs_output.txt
