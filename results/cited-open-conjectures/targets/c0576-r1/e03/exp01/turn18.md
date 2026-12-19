```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic

# In the two-skew-line shell a=m+n+2, test whether the apparently
# dangerous product d_A*d_B can exceed N. Use only interval cuts whose
# coefficients of m and n cancel, so the resulting patterns cover all
# anchor heights at once. No inference from a floating-point LP.
E=255
pt=[1<<i for i in range(8)]
pairs=[17,34,68,136]
L=[x for x in range(256) if x.bit_count()==2]
Q=[x|y for x,y in combinations(pairs,2) if x|y!=85]
H=sorted(Q+[h for h in range(256) if h.bit_count()==3 and all(h&q!=h for q in Q)])
I={l:{h for h in H if l&h==l} for l in L}
J={h:{l for l in L if h&l==l} for h in H}
G=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for fl in range(16):
        g=[0]*256
        for s in range(1,256):
            i=(s&-s).bit_length()-1
            g[s]=g[s&(s-1)]|1<<(pi[i%4]+4*((i//4)^((fl>>(i%4))&1)))
        G.append(g)
anchors=[(i,j) for i,j in combinations(L,2) if not I[i]&I[j]
         and (i,j)==min(tuple(sorted((g[i],g[j]))) for g in G)]

def subsets(xs):
    a=[()]
    for x in xs:a += [s+(x,) for s in a]
    return a

def prepare(A,B):
    # For every disjoint pair of anchor demands on [u,E], any
    # further disjoint residual demand shares the same budget of 2.
    # Record nonanchor flats that cannot cost 2 if either chosen
    # anchor demand already has excess 2.
    aa=[A,*I[A]];bb=[B,*I[B]]
    residual=set(L+H)-set(aa+bb)
    ban={x:set() for x in aa+bb}
    for f in aa:
        for g in bb:
            u=f&g
            if u.bit_count()>1:continue
            for z in residual:
                if z&f==u and z&g==u:
                    ban[f].add(z);ban[g].add(z)
    # A heavy residual line forces all its incident residual plane
    # heights (pencil excesses included) to be at least two.
    force={l:{l}|I[l] for l in L if l not in (A,B)}
    # Two distinct heavy lines in an off-pencil plane cost >=4 by
    # either its point-star interval or its empty-bottom interval.
    rest=set(H)-I[A]-I[B]
    conflict={l:{j for j in force if j!=l and I[l]&I[j]&rest} for l in force}
    # Two heavy lines skew to BOTH anchors would have to be disjoint
    # (else they share an off-pencil plane), and four disjoint lines
    # would have cost m+n+4.
    neither={l for l in force if not I[l]&(I[A]|I[B])}
    for l in neither:conflict[l]|=neither-{l}
    return aa,bb,ban,force,conflict

def tally(A,B):
    aa,bb,ban,force,conflict=prepare(A,B)
    ans=Counter(); defects=Counter();examples={}
    for ea in subsets(aa[1:]):
        for eb in subsets(bb[1:]):
            # An excess-two plane in each pencil has combined height
            # m+n+4=a+2. Their intersection must be a height-two line.
            forced={f&g for f in ea for g in eb}
            if any(l.bit_count()!=2 for l in forced):continue
            marked=set(ea+eb)
            forbid=set().union(*(ban[h] for h in marked))
            pool={l for l,req in force.items() if not req&forbid and req&(I[A]|I[B])<=marked}
            if not forced<=pool or any(conflict[l]&forced for l in forced):continue
            pool-=forced|set().union(*(conflict[l] for l in forced))
            def visit(S,pool):
                da=len(ea)+sum(not I[l]&I[A] for l in S)
                db=len(eb)+sum(not I[l]&I[B] for l in S)
                N=len(S)
                ans["supports"]+=1
                # Big nef implies d_A<=n and d_B<=m. Indeed
                # D^2 h_A=4+4n-s_A>0 with s_A>=4d_A, and likewise
                # for B. Strict positivity follows by Hodge index:
                # D h_A h_B=2, h_A^2=0, D^3>0.
                n0=max(2,da);m0=max(2,db)
                pmin=m0*n0-m0*da-n0*db+N
                if pmin<0:
                    ans["negative orthant corner"]+=1
                    key=(da,db,N)
                    defects[key]+=1
                    examples.setdefault(key,(A,B,tuple(sorted(ea)),tuple(sorted(eb)),tuple(sorted(S))))
                while pool:
                    l=pool.pop()
                    visit(S|{l},pool-conflict[l])
            visit(forced,pool)
    return ans,defects,examples

s=monotonic();total=Counter();types=Counter();eg={}
for A,B in anchors:
    counts,types1,e=tally(A,B)
    total+=counts;types+=types1
    for k,v in e.items():eg.setdefault(k,v)
print("skew anchor orbits",len(anchors),"support incidences",dict(total),
      "seconds",round(monotonic()-s,2))
print("negative-corner signatures (dA,dB,N):",
      sorted(types.items())[:80],"number of signatures",len(types))
print("representatives with largest algebraic deficit:",
      [(k,eg[k]) for k in sorted(types,key=lambda k:k[0]*k[1]-k[2],reverse=True)[:5]])
```
