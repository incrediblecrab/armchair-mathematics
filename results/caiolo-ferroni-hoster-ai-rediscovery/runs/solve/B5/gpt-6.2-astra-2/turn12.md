```python
# Exact exhaustive check: dualize so that rank <= 3 configurations suffice.
# No field representation is assumed. Include dual loops and parallel classes.
import itertools, collections, math
import networkx as nx
import sympy as sp

def graph(m, lines, weights):
    G = nx.Graph()
    for i,w in enumerate(weights):
        G.add_node(i, c=str(w))
    for j,L in enumerate(lines,m):
        G.add_node(j,c="L")
        G.add_edges_from((i,j) for i in range(m) if L>>i&1)
    return G

def new(G, buckets):
    # This first key only filters candidates; equality is tested by isomorphism.
    key=nx.weisfeiler_lehman_graph_hash(G,node_attr="c",iterations=3)
    bucket=buckets[key]
    if any(nx.is_isomorphic(G,F,node_match=lambda a,b:a["c"]==b["c"]) for F in bucket):
        return False
    bucket.append(G)
    return True

def extend(m,lines):
    pairs=[(1<<i)|(1<<j) for i,j in itertools.combinations(range(m),2)]
    all_lines=lines+tuple(p for p in pairs if not any((p&L)==p for L in lines))
    # Exactly a disjoint family of old lines can acquire the new point.
    def rec(k,used,chosen):
        yield tuple(L for L in lines if L not in chosen)+tuple(L|(1<<m) for L in chosen)
        for t in range(k,len(all_lines)):
            L=all_lines[t]
            if not used&L:
                yield from rec(t+1,used|L,chosen+(L,))
    yield from rec(0,0,())

simple={0:[()]}
for m in range(9):
    buckets=collections.defaultdict(list); out=[]
    for lines in simple[m]:
        for ls in extend(m,lines):
            if new(graph(m+1,ls,[1]*(m+1)),buckets):out.append(ls)
    simple[m+1]=out
print("Unlabeled linear spaces (including the collinear ones):",
      [len(simple[m]) for m in range(10)],flush=True)

def compositions(n,m):
    if not m:
        if not n:yield ()
        return
    for v in range(1,n-m+2):
        for vs in compositions(n-v,m-1):yield (v,)+vs

def H(n,m,ls,wt):
    end=(1<<n)-1
    sr=[min(3,S.bit_count()) for S in range(1<<m)]
    for L in ls:
        S=L
        while S:
            sr[S]=min(2,sr[S]); S=(S-1)&L
    k=sr[-1];bits=[]
    for j,w in enumerate(wt):bits += [1<<j]*w
    bits += [0]*(n-len(bits))
    sup=[0]*(end+1)
    for S in range(1,end+1):
        a=S&-S;sup[S]=sup[S-a]|bits[a.bit_length()-1]
    r=[S.bit_count()-k+sr[sup[end^S]] for S in range(end+1)]
    F={};d=r[-1];v=[0]*(d+1)
    for S,s in enumerate(r):
        rest=end^S
        while rest:
            b=rest&-rest
            if r[S|b]==s:break
            rest-=b
        if rest:continue
        f=[1] if not s else [0]*(s+1)
        if s:
            T=S
            while T:
                T=(T-1)&S
                if T not in F:continue
                gap=s-r[T];sign=(-1)**(gap+1)
                # F_T * (1+x+...+x^gap), via a running sum.
                t=F[T];z=0
                for j in range(s+1):
                    if j<len(t):z+=t[j]
                    if j>gap:z-=t[j-gap-1]
                    f[j]+=sign*z
        F[S]=f
        for j,c in enumerate(f):v[j]+=(-1)**(d-s)*c
    assert v[0]==0 and v[1:]==v[:0:-1] and v[1]>0
    return tuple(v[1:])

x=sp.Symbol("x")
def certified(h):
    d=len(h)-1;g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(c*math.comb(d-2*i,k-i) for i,c in enumerate(g)))
    assert min(g)>=0 and g[0]>0
    f=sp.Poly.from_list(g[::-1],x).sqf_part()
    return f.count_roots(-sp.oo,0)==f.degree()
for n in [8,9]:
    counts=collections.Counter();polys={}
    for m in range(n+1):
        for ls in simple[m]:
            k=m if m<2 else 2 if (m==2 or (1<<m)-1 in ls) else 3
            # One simple geometry at each rank 0,1,2 per admissible m.
            buckets=collections.defaultdict(list)
            for s in range(m,n+1):
                for wt in compositions(s,m):
                    if not new(graph(m,ls,wt),buckets):continue
                    h=H(n,m,ls,wt);counts[n-k]+=1
                    if h not in polys:polys[h]=certified(h)
                    if not polys[h]:
                        print("NONREAL",n,m,ls,wt,h,flush=True);raise SystemExit
    print("n =",n,"counts by primal rank",sorted(counts.items()),
          "distinct polynomials certified",len(polys),flush=True)
```

