```python
from itertools import combinations as C, product
from collections import Counter
import networkx as nx

def build():
    def adj(n, edges):
        a = [0]*n
        for i,j in edges:
            a[i] |= 1<<j
            a[j] |= 1<<i
        return tuple(a)

    def dcases(s):
        d = s+2
        for ab,na,nb,nab in product(range(2), range(7), range(7), range(7)):
            nz = s-na-nb-nab
            if nz<0 or max(na,nb)+nab+ab>6: continue
            typ = [0]*nz+[1]*na+[2]*nb+[3]*nab
            A = adj(d, ([(0,1)] if ab else [])+[(i,j) for j,t in enumerate(typ,2) for i in range(2) if t>>i&1])
            e = sum(v.bit_count() for v in A)//2
            if e<3: continue
            covers = []
            sig = []
            for a,b in C(range(d),2):
                m = (1<<a)|(1<<b)
                if any(A[j]&~m for j in range(d) if not (m>>j&1)): continue
                covers.append(m)
                x = (A[a]&~m&~A[b]).bit_count()
                y = (A[b]&~m&~A[a]).bit_count()
                sig.append((int(bool(A[a]&(1<<b))), min(x,y), max(x,y), (A[a]&A[b]).bit_count()))
            if (ab,na,nb,nab)!=min(sig): continue
            dom = sorted({0}|set(covers)|{1<<j for m in covers for j in range(d) if m>>j&1})
            if any(not a and 1<<j not in dom for j,a in enumerate(A)): continue
            yield A,e,dom

    xs = [adj(6,g.edges) for g in nx.graph_atlas_g() if len(g)==6]
    def induced(A,M):
        return sum((a&M).bit_count() for i,a in enumerate(A) if M>>i&1)//2

    def projections(A,B,dom,slack):
        # A is F[D], B is F[X]; only cut edges remain unknown.
        d = len(A)
        full = (1<<d)-1
        sizes = [a.bit_count() for a in A]
        xmax = [min(6,1+b.bit_count()+2) for b in B]
        out = [[] for _ in range(6)]
        for t in (2,3,4):
            skips = []
            for u in C(range(d),4-t):
                U = sum(1<<j for j in u)
                c = induced(A,U)
                if c>slack: continue
                V = full^U
                edges = induced(A,V)
                active = sum(1 for j in range(d) if (V>>j&1) and A[j]&V)
                skips.append((U,c,edges,active))
            for ts in C(range(6),t):
                T = sum(1<<j for j in ts)
                R = 63^T
                cost = induced(B,T)+sum(6-xmax[j] for j in ts)
                if cost>slack: continue
                base = 5-t+induced(B,R)
                for U,c,ed,ad in skips:
                    if cost+c>slack or base+ed>6: continue
                    for x in range(6):
                        if not R>>x&1: continue
                        # All remaining X other than x are adjacent to the root in Q.
                        ax = 6-t+int(bool(B[x]&R))
                        if ax+ad<=5:
                            out[x].append((T,U))
        return out

    profiles = []
    for s in range(4,15):
        counts = Counter()
        for A,e,dom in dcases(s):
            counts['D']+=1
            d=len(A)
            # Every row is contained in some 2-cover. For any column set L,
            # bound total cut size by its capacities plus the row maxima outside L.
            Ls = {0,(1<<d)-1,*dom}
            for B in xs:
                b = sum(i.bit_count() for i in B)//2
                allowed = [[m for m in dom if m.bit_count()<=5-row.bit_count()] for row in B]
                for E in (30,31):
                    w=E-6-e-b
                    if w<0 or w>12: continue
                    if any(w>sum(6-A[j].bit_count() for j in range(d) if L>>j&1)+
                           sum(max((m&~L).bit_count() for m in ds) for ds in allowed) for L in Ls): continue
                    if sum(1 for a in A if not a)>w: continue
                    counts['budget']+=1
                    P=projections(A,B,dom,31-E)
                    if not all(P): continue
                    counts['root-projections']+=1
                    profiles.append((s,E,A,B,allowed,min(range(6),key=lambda x:len(P[x])),P))
        print(s,dict(counts),flush=True)
    return profiles

profiles=build()
import pickle
with open('p5m9_root_profiles.pkl','wb') as f:
    pickle.dump(profiles,f)
print('retained profiles',len(profiles))
```
