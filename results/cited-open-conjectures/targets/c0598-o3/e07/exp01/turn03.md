```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Minisat22

unresolved = {
    29:[0],34:[0],40:[0],42:[0],44:[0,1],45:[0],46:[0,512],
    48:[0,1],49:[0,512],50:[0,2,266],
    51:[0,2,19,32,183,608,1023],52:[0,1,15,19,183,191,511,1023]
}
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def inner(A,S):
    return sum(((A[u]>>v)&1)<<i for i,(u,v) in enumerate(combinations(S,2)))

def pathcount(A,k):
    def go(v,avail,left):
        if left==1:
            return 1
        return sum(go(w,avail&~A[v],left-1) for w in bits(avail&A[v]))
    return sum(go(v,((1<<len(A))-1)^(1<<v),k) for v in range(len(A)))//2

def three(A):
    closed=[q|(1<<i) for i,q in enumerate(A)]
    places=list(combinations_with_replacement(range(len(A)),3))
    full=(1<<len(A))-1
    safe=[full&~(closed[a]|closed[b]|closed[c]) for a,b,c in places]
    if not all(safe):
        return True
    ix={c:i for i,c in enumerate(places)}
    moves=[{ix[tuple(sorted(p))] for p in product(*(bits(closed[v]) for v in c))}
           for c in places]
    while all(safe):
        pre={}
        for s in set(safe):
            q=0
            for v in bits(s):
                q|=closed[v]
            pre[s]=q
        new=safe[:]
        for i,js in enumerate(moves):
            for j in js:
                new[i]&=pre[safe[j]]
                if not new[i]:
                    break
        if new==safe:
            return False
        safe=new
    return True

# Exact no-P6 clauses between two fixed induced pieces, no limit on cross edges.
templates={}
for h in range(1,6):
    T=defaultdict(set)
    for p in permutations(range(6)):
        if p[0]>p[-1]:
            continue  # select one of the two reflected position vectors
        B=tuple(range(h))
        H=tuple(range(h,6))
        def mask(pairs):
            return sum(1<<j for j,(a,b) in enumerate(pairs) if abs(p[a]-p[b])==1)
        T[mask(combinations(B,2)),mask(combinations(H,2))].add(mask(product(B,H)))
    templates[h]=T

def holepath(kind):
    n=int(kind[1:])
    H=[0]*n
    for v in range(n-1):
        edge(H,v,v+1)
    if kind[0]=='C':
        edge(H,0,n-1)
    return H

@lru_cache(None)
def byinner(A,h):
    d=defaultdict(list)
    for S in combinations(range(len(A)),h):
        d[inner(A,S)].append(S)
    return d

class Probe:
    def __init__(self,B,H,priv,allowed):
        self.B,self.H,self.priv,self.allowed=B,H,priv,allowed
        n=len(B); f=len(H)
        self.n,self.f=n,f
        def var(i,j):
            return 1+i*f+j
        self.var=var
        sl=self.sl=Minisat22()
        for j in range(f):
            sl.add_clause([var(i,j) for i in range(5)])
        for h,T in templates.items():
            for (kb,kh),masks in T.items():
                Us=byinner(tuple(B),h).get(kb,())
                Vs=byinner(tuple(H),6-h).get(kh,())
                if not Us or not Vs:
                    continue
                signs=[tuple(-1 if m>>j&1 else 1 for j in range(h*(6-h))) for m in masks]
                for U,V in product(Us,Vs):
                    ids=[var(i,j) for i,j in product(U,V)]
                    for sign in signs:
                        sl.add_clause([a*b for a,b in zip(ids,sign)])
        self.cuts=0

    def solve(self,guards):
        B,H,n,f=self.B,self.H,self.n,self.f
        sl,var=self.sl,self.var
        asm=[-var(i,j) for i in guards for j in range(f)]
        while sl.solve(assumptions=asm):
            pos=set(x for x in sl.get_model() if x>0)
            A=B[:]+[q<<n for q in H]
            for i,j in product(range(n),range(f)):
                if var(i,j) in pos:
                    edge(A,i,n+j)
            groups=[[v for v in range(5,n+f) if A[v]&31 == 1<<d] for d in self.priv]
            cuts=0
            for S in product(*groups):
                if inner(A,S) in self.allowed:
                    continue
                ids={var(d,v-n) for v in S if v>=n for d in range(5)}
                ids.update(var(min(u,v),max(u,v)-n) for u,v in combinations(S,2)
                           if min(u,v)<n<=max(u,v))
                assert ids
                sl.add_clause([-x if x in pos else x for x in sorted(ids)])
                cuts+=1
            self.cuts+=cuts
            if not cuts:
                return A
        return None

atlas=nx.graph_atlas_g()
tot=Counter()
start=time.monotonic()
for ix,ms in unresolved.items():
    G=atlas[ix]
    core=[sum(1<<v for v in G[i]) for i in range(5)]
    priv=sorted(set(range(5))-set(nx.articulation_points(G)))
    pairs=list(combinations(priv,2)); pi={p:i for i,p in enumerate(pairs)}
    maps={tuple(pi[tuple(sorted((a[u],a[v])))] for u,v in pairs)
          for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    canonical=[min(sum(1<<a[j] for j in bits(m)) for a in maps)
               for m in range(1<<len(pairs))]
    for m in sorted(ms,key=lambda m:(-m.bit_count(),-m)):
        if time.monotonic()-start>260:
            print("time limit between scaffolds",dict(tot),flush=True)
            raise SystemExit
        # Among private selections for this same D choose a maximum by (#edges, orbit mask).
        allowed={j for j,t in enumerate(canonical) if t in ms
                 and (t.bit_count(),t)<=(m.bit_count(),m)}
        B=core[:]+[0]*len(priv)
        for j,d in enumerate(priv):
            edge(B,d,5+j)
        for j,(u,v) in enumerate(combinations(range(5,len(B)),2)):
            if m>>j&1:
                edge(B,u,v)
        probes={}
        def get(kind):
            if kind not in probes:
                probes[kind]=Probe(B,holepath(kind),priv,allowed)
            return probes[kind]
        bad=None; sample=None; ct=Counter()
        for size in (1,2):
            for guards in combinations(range(len(B)),size):
                # If one guard suffices to leave only P5-free components, two
                # mobile cops win. With two guards, a chordal remainder suffices.
                for kind in (('P5',) if size==1 else ('C4','C5','C6')):
                    A=get(kind).solve(guards)
                    ct[(kind,A is not None)]+=1
                    if A is not None:
                        if sample is None or len(A)>len(sample):
                            sample=A
                        break
                else:
                    bad=guards
                    break
            if bad is not None:
                break
        # Disjoint fresh probe vertices cost no generality: use true twins of
        # any overlapping witness vertices. Induced P6 is prime, and the twins
        # don't change any private-selection masks (core twins see >=2 in D).
        cuts=sum(p.cuts for p in probes.values())
        for p in probes.values():
            p.sl.delete()
        samplewin=None
        if sample:
            assert pathcount(sample,6)==0
            samplewin=three(sample)
            if not samplewin:
                print("CANDIDATE adjacency rows", sample, flush=True)
        tot['tested']+=1
        tot['excluded_as_maximum']+=bad is not None
        tot['sample_three_wins']+=samplewin is True
        tot['private_cuts']+=cuts
        for k,v in ct.items():
            tot[k]+=v
        print(ix,m,'blocking guards',bad,'queries',dict(ct),'cuts',cuts,
              'sample n,3-win',(len(sample),samplewin) if sample else None,flush=True)
print('totals',dict(tot),'seconds',round(time.monotonic()-start,1))
```
