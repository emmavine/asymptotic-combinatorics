import networkx as nx, sys
N,g,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
G=nx.complement(nx.random_regular_graph(N-1-g,N,seed=seed))
with open(f"g_{N}_{g}.txt","w") as f:
    f.write(f"{N} {g}\n"); f.writelines(f"{u} {v}\n" for u,v in G.edges())
