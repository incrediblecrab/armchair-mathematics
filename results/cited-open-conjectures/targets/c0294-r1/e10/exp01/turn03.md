```python
from itertools import product, combinations, permutations
from math import comb
from pysat.solvers import Glucose4

hs = ((12,1,0),(8,2,0),(4,3,0),(0,4,0),(5,0,1),(1,1,1))
def profiles(h):
    for p in product(*(range(n+1) for n in h)):
        q = [4]+[0]*(14-sum(h))
        for i,(a,b) in enumerate(zip(h,p),1):
            q += [i]*b+[-i]*(a-b)
        if sum(q)==0:
            yield tuple(sorted(q))

# Hall: enlarge N+(S) to N of size |S|-1. A=S\N lies in one
# class; B=N\S has size |A|-1; C=S&N; D=outside. D -> C,
# D -> A and A -> C whenever endpoints are in different classes.
def cross(p,q):
    return sum(p)*sum(q)-sum(i*j for i,j in zip(p,q))
def internal(p):
    return comb(sum(p),2)-sum(comb(i,2) for i in p)
hall = set()
for a in (1,2,3):
    A=(a,0,0,0,0)
    for B in product(range(a),repeat=5):
        if sum(B)!=a-1 or B[0]+a>3: continue
        cap=tuple(3-i-j for i,j in zip(A,B))
        for C in product(*(range(i+1) for i in cap)):
            D=tuple(i-j for i,j in zip(cap,C))
            c,d=sum(C),sum(D)
            amin=cross(A,C)-6*a
            amax=amin+cross(A,B)
            cmax=internal(C)+cross(C,B)-6*c
            dmin=6*d-internal(D)-cross(D,B)
            hall.add((a,c,d,amin,amax,cmax,dmin))
for h in hs:
    counts=[]
    for q in profiles(h):
        opts={}
        for a in (1,2,3):
            for ix in combinations(range(15),a):
                rem=tuple(x for j,x in enumerate(q) if j not in ix)
                opts.setdefault(a,set()).add((sum(q[j] for j in ix),rem))
        counts.append(sum(any(lo<=u<=hi and sum(rem[:c])<=cm and
                              (sum(rem[-d:]) if d else 0)>=dm
                              for u,rem in opts[a])
                          for a,c,d,lo,hi,cm,dm in hall))
    print("Hall survivors",h,counts,flush=True)

# Test a sufficient two-cycle lemma, initially using only backbone arcs.
# Unless some direction injects into crossing holes by shifting one
# step along (i,j)->(i+1,j-1), there are both ++ and -- shifted pairs.
def pairtest(a,b):
    s=Glucose4()
    add=s.add_clause
    def P(i,j): return 1+3*((i%a)*b+j%b)
    def M(i,j): return P(i,j)+1
    def H(i,j): return P(i,j)+2
    for i,j in product(range(a),range(b)):
        vals=(P(i,j),M(i,j),H(i,j))
        add(vals)
        for u,v in combinations(vals,2): add([-u,-v])
    # Each hole-component is a star on at most three vertices.
    for i in range(a):
        for js in combinations(range(b),3): add([-H(i,j) for j in js])
        for j in range(b): add([-H(i,j),-H(i,j+1)])
    for j in range(b):
        for ii in combinations(range(a),3): add([-H(i,j) for i in ii])
        for i in range(a): add([-H(i,j),-H(i+1,j)])
    for i,j in product(range(a),range(b)):
        for t in range(a):
            if t==i: continue
            for u in range(b):
                if u!=j: add([-H(i,j),-H(t,j),-H(i,u)])
    add([P(0,0)]); add([P(1,-1)])
    witnesses=[]
    for i,j in product(range(a),range(b)):
        v=3*a*b+len(witnesses)+1
        witnesses.append(v)
        add([-v,M(i,j)]); add([-v,M(i+1,j-1)])
    add(witnesses)
    # Forbid every Hamiltonian reconnection cutting <=3 arcs per cycle.
    for k in (1,2,3):
        cycles=[]
        for tail in permutations(range(1,k)):
            z=(0,)+tail
            nxt=dict(zip(z,z[1:]+z[:1]))
            cycles.append(nxt)
        for A in combinations(range(a),k):
            for B in combinations(range(b),k):
                for f in permutations(range(k)):
                    left=[-P(A[i], B[f[i]-1]+1) for i in range(k)]
                    for nxt in cycles:
                        add(left+[-M(A[nxt[i]-1]+1,B[f[i]]) for i in range(k)])
    s.conf_budget(30000)
    ans=s.solve_limited()
    print("pair",a,b,"both bad shifts with no <=6-cross merge",ans,
          "conflicts",s.accum_stats()["conflicts"],flush=True)
    if ans:
        model=set(s.get_model())
        print("/".join("".join("+" if P(i,j) in model else "-" if M(i,j) in model else "."
                               for j in range(b)) for i in range(a)),flush=True)
    s.delete()
for a in range(3,8):
    pairtest(a,15-a)
```
