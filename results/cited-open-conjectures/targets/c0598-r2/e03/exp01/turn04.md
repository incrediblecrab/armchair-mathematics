```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def cyc(a,b,h):
    return (a-b)%h in (1,h-1)

def path6(A):
    def dfs(u,depth,avail):
        if depth==6:
            return True
        return any(dfs(v,depth+1,avail & ~A[u] & ~(1<<v))
                   for v in bits(avail & A[u]))
    return any(dfs(u,1,((1<<len(A))-1) ^ (1<<u)) for u in range(len(A)))

def cores(h):
    # Enumerate exactly the possible induced subgraphs consisting of
    # C6 and a labeled hole missed by opposite guards 0 and 3.
    n=6+h
    s=Minisat22(bootstrap_with=[[1]])
    E=[[1]*n for _ in range(n)]
    top=1
    for u,v in combinations(range(n),2):
        if v<6:
            e=1 if cyc(u,v,6) else -1
        elif u>=6:
            e=1 if cyc(u,v,h) else -1
        elif u in (0,3):
            e=-1
        else:
            top+=1
            e=top
        E[u][v]=E[v][u]=e

    # Every six-vertex path ordering either contradicts a fixed edge
    # or gives exactly the following blocking clause on cross edges.
    cuts=set()
    pairs=list(combinations(range(6),2))
    for p in permutations(range(n),6):
        if p[0]>p[-1]:
            continue
        ls=[]
        for i,j in pairs:
            l=E[p[i]][p[j]]*(-1 if j==i+1 else 1)
            if l==1:
                break
            if l!=-1:
                ls.append(l)
        else:
            cuts.add(tuple(sorted(ls)))
    s.append_formula(sorted(cuts))

    cols=(1,2,4,5)
    def lex(aa,bb):
        nonlocal top
        pr=1
        for a,b in zip(aa,bb):
            if a==b:
                continue
            s.add_clause([-pr,a,-b])
            top+=1
            s.add_clause([-pr,-a,-b,top])
            s.add_clause([-pr,a,b,top])
            pr=top
    xs=[E[i][j+6] for j in range(h) for i in cols]
    perms=[]
    for f,sg,b,d in product((0,3),(-1,1),range(h),(-1,1)):
        ys=[E[(f+sg*i)%6][6+(b+d*j)%h] for j in range(h) for i in cols]
        lex(xs,ys)
        perms.append(tuple(xs.index(l) for l in ys))

    hist=Counter()
    by_degree=Counter()
    by_components=Counter()
    quantified=0
    ext_hist=Counter()
    all_cores=[]
    while s.solve():
        m=s.get_model()
        word=tuple(int(m[e-1]>0) for e in xs)
        orbit={tuple(word[k] for k in perm) for perm in perms}
        assert word==max(orbit)
        A=[sum((1<<j) for j,e in enumerate(row) if (m[abs(e)-1]>0)==(e>0))
           for row in E]
        assert not path6(A)
        foldcount=sum(not(A[u] & ~(1<<u) & ~A[v])
                      for u,v in permutations(range(n),2))
        hist[(sum(word),foldcount==0)]+=1
        by_degree[max(a.bit_count()-1 for a in A)]+=1
        by_components[(sum(word)>0,foldcount==0)]+=1
        quantified+=len(orbit)
        all_cores.append((A,word,foldcount))
        s.add_clause([-e if b else e for e,b in zip(xs,word)])
    s.delete()
    print("h",h,"complete P6 clauses",len(cuts),"orbits",len(all_cores),
          "labeled cross matrices",quantified,
          "orbits by (connected,already fold-free)",dict(sorted(by_components.items())),
          "maximum core degree",dict(sorted(by_degree.items())),flush=True)
    return all_cores

def extension_types(A):
    # A P6 using the new vertex x either has x as an end or removing
    # x splits it into two paths. Exhaust all orderings of the other
    # five vertices; compile each into a forbidden five-bit pattern.
    n=len(A)
    masks=set()
    for seq in permutations(range(n),5):
        if seq[0]>seq[-1]:
            continue
        for k in range(6):
            p=seq[:k]+(n,)+seq[k:]
            yes=no=0
            for i,j in combinations(range(6),2):
                u,v=p[i],p[j]
                if n in (u,v):
                    w=v if u==n else u
                    if j==i+1:
                        yes|=1<<w
                    else:
                        no|=1<<w
                elif bool(A[u]>>v&1)!=(j==i+1):
                    break
            else:
                masks.add((yes,no))
    full=(1<<n)-1
    allowed=bytearray([1])*(full+1)
    for yes,no in masks:
        free=full^(yes|no)
        sub=free
        while True:
            allowed[yes|sub]=0
            if not sub:
                break
            sub=(sub-1)&free
    return [i for i,x in enumerate(allowed) if x]

start=monotonic()
for h in (4,5,6):
    cs=cores(h)
    # Inspect representative connected cores at low, median and high
    # cross-edge count. A projection of any full SAT model must use
    # only admissible one-vertex extensions of its own core.
    cc=sorted((sum(word),word,A,fc) for A,word,fc in cs if any(word))
    for idx in sorted(set([0,len(cc)//2,len(cc)-1])) if cc else []:
        edges,word,A,fc=cc[idx]
        ts=extension_types(A)
        for t in (0,1,(1<<len(A))-1,ts[len(ts)//2]):
            B=[row|(((t>>i)&1)<<len(A)) for i,row in enumerate(A)]+[t|(1<<len(A))]
            assert (t in ts)==(not path6(B))
        folds=[(u,v) for u,v in permutations(range(len(A)),2)
               if not A[u]&~(1<<u)&~A[v]]
        hopeless=sum(not any(t>>u&1 and not (t>>v&1) for t in ts) for u,v in folds)
        print(" representative","".join(map(str,word)),"cross edges",edges,
              "admissible exterior types",len(ts),"core folds",fc,
              "folds impossible to separate even with arbitrarily many exterior vertices",hopeless,
              flush=True)
print("elapsed",round(monotonic()-start,2))
```
