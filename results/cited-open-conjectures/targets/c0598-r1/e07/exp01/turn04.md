```python
from itertools import combinations, combinations_with_replacement
from time import monotonic

# Complete branches of seeds 0 and 4 by a structured choice of fresh vertices.
# In each part P_h there is one vertex per label i. Between different parts
# join unequal labels. Neutral vertices n_A see label i in every part iff i in A.
# b sees all parts except P_1; d sees all parts except P_0. Only b,d see s.
def bits(x):
    while x:
        t = x & -x
        yield t.bit_length()-1
        x ^= t

def host(m,a,h):
    subsets = list(combinations(range(m),a))
    s,b,d = 0,1,2
    P = [[3+j*m+i for i in range(m)] for j in range(h)]
    N = {A:3+h*m+j for j,A in enumerate(subsets)}
    E = [0]*(3+h*m+len(N))
    def edge(v,w):
        E[v] |= 1<<w
        E[w] |= 1<<v
    edge(s,b)
    edge(s,d)
    for j in range(h):
        for i,v in enumerate(P[j]):
            if j != 1: edge(b,v)
            if j != 0: edge(d,v)
            for k in range(j):
                for t,w in enumerate(P[k]):
                    if i != t: edge(v,w)
            for A,w in N.items():
                if i in A: edge(v,w)
    return E,P,N

def path_counts(E,k,only_marked=False):
    marked=other=0
    witness=None
    def dfs(seq,available):
        nonlocal marked,other,witness
        v=seq[-1]
        if len(seq)==k:
            if seq[0]<v:
                if 0 in seq: marked+=1
                else: other+=1
                if witness is None: witness=seq
            return
        if only_marked and 0 not in seq and not (available&1): return
        nxt=E[v]&available
        for w in bits(nxt):
            dfs(seq+(w,),available&~(E[v]|1<<v))
    full=(1<<len(E))-1
    for v in range(len(E)): dfs((v,),full&~(1<<v))
    return marked,other,witness

def game(E,Q,domain,t):
    cl=[x|1<<i for i,x in enumerate(E)]
    C=list(combinations_with_replacement(bits(domain),t))
    ix={c:i for i,c in enumerate(C)}
    moves=[]
    safe=[]
    from itertools import product
    for c in C:
        mask=Q
        for v in c: mask &= ~cl[v]
        safe.append(mask)
        moves.append(sorted({ix[tuple(sorted(d))] for d in product(*(bits(cl[v]&domain) for v in c))}))
    rows=safe[:]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in rows))
        supports=[]
        for row in rows:
            x=0
            for v in bits(row): x |= cl[v]
            supports.append(x)
        new=[]
        for x,ds in zip(rows,moves):
            for d in ds:
                x &= supports[d]
                if not x: break
            new.append(x)
        if rows==new: return ix,rows,hist
        rows=new

def test(m,a,h):
    E,P,N=host(m,a,h)
    n=len(E); full=(1<<n)-1
    # Structural path check for large candidates: for a common vertex w,
    # nonneighbors of w in Q\N(b) and Q\N(d) each form independent sets.
    # Check marked paths directly on every six-set containing s and at
    # least one of its two neighbors, using the unique possible path order.
    def marked_witness():
        Q=full&~7
        for x,y in [(1,2),(2,1)]:
            for i in bits(E[x]&Q):
                for j in bits(E[i]&Q&~E[x]):
                    for k in bits(E[j]&Q&~(E[x]|E[i]|1<<i)):
                        for l in bits(E[k]&Q&~(E[x]|E[i]|E[j]|1<<i|1<<j)):
                            return (0,x,i,j,k,l)
                        if not ((E[y]>>i|E[y]>>j|E[y]>>k)&1):
                            return (y,0,x,i,j,k)
                    if E[y] & ((1<<i)|(1<<j)): continue
                    for k in bits(E[y]&Q&~(E[x]|E[i]|E[j]|1<<i|1<<j)):
                        return (k,y,0,x,i,j)
    assert marked_witness() is None
    ix,rows,hist=game(E,full&~7,full&~1,2)
    print("m,a,h",m,a,h,"order",n,"marked P6=0","restricted rounds",hist,flush=True)
    if not any(rows): return False
    win=lambda x,y,w: bool(rows[ix[tuple(sorted((x,y)))]] & (1<<w))
    for i,c in enumerate(P[0]):
        r=P[1][i]
        if not win(1,c,r): continue
        for A,z in N.items():
            if i not in A: continue
            for j,u in enumerate(P[0]):
                if j in A or not win(c,z,u): continue
                for B,v in N.items():
                    if B==A or i not in B or not win(1,z,v): continue
                    seed=(0,1,c,z,r,2,u,v)
                    print("FINITE MARKED SURVIVOR",m,a,h,"(s,b,c,z,r,d,u,v)",seed,
                          "exit mask",4*int(j in B),"adjacency",E,flush=True)
                    print("restricted fixed point: rows",len(rows),"minimum",min(x.bit_count() for x in rows),
                          "required masks",[rows[ix[tuple(sorted(pair))]] for pair in [(1,c),(c,z),(1,z)]],
                          flush=True)
                    if n<=38:
                        print("all induced P6s (marked,unmarked,witness)",path_counts(E,6),flush=True)
                    # Explicit small global upper bound if present.
                    for t in (2,3):
                        ds=next((D for D in combinations(range(n),t)
                                 if not any(all(v!=w and not(E[v]>>w&1) for w in D) for v in range(n))),None)
                        if ds:
                            print("global dominating set",ds,flush=True)
                            break
                    return True
    print("nonempty fixed point but no simultaneous prescribed triple",flush=True)
    return False

done=False
for h,m,a in [(3,4,2),(3,5,2),(4,4,2),(3,5,3),(4,5,2),(5,5,2),
              (3,6,2),(4,6,3),(3,7,3),(4,7,3)]:
    if test(m,a,h):
        done=True
        break
print("finite witness found:",done)
```
