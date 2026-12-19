```python
from itertools import combinations, product, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Finish the mixed-incidence (5,5), cap 7 case. For a clean anchor (only
# its private x outside), room for at most one same-shore neighbor implies
# a restricted win by the preceding local test: the hard component needs
# at least two colors on that shore. Otherwise EVERY anchor has precisely
# two outside neighbors, no same-shore edges, and appears in exactly one
# of the four extra masks. These masks partition the ten anchors.
def parts(s,k):
    if k==1:
        yield (s,)
    else:
        for i in range(s+1):
            for t in parts(s-i,k-1): yield (i,)+t

types=set()
for a,b in product(parts(5,4),repeat=2):
    if any(not 1<=i+j<=7 for i,j in zip(a,b)): continue
    f=tuple(sorted(zip(a,b)))
    types.add(min(f,tuple(sorted((j,i) for i,j in f))))

def build(f):
    a=b=0; M=[1<<i for i in range(10)]
    for i,j in f:
        M.append((((1<<i)-1)<<a)|(((1<<j)-1)<<(5+b)))
        a+=i; b+=j
    assert a==b==5
    return M

def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v

# For a hole H avoiding a fixed pair, each color hitting H must cover
# every edge of H. Otherwise it sees the first of three consecutive
# vertices only, giving t-b-a-y-z-w, with the missing same/opposite
# anchors t,b. Every color occurs on only two vertices, hence L=4,
# and the two occurrences must be opposite. Enumerate these possible
# marked squares exactly, without assuming any outsider edges.
def squares(M):
    bymask={}
    for i,j in combinations(range(14),2):
        bymask.setdefault(M[i]&M[j],[]).append((i,j))
    # On a C4 every label occurs at antipodes. Consequently opposite
    # outsider vertices have identical (nonempty) anchor masks.
    H=[]
    for i,j in combinations(range(14),2):
        if M[i]!=M[j]: continue
        for k,l in combinations(range(i+1,14),2):
            if len({i,j,k,l})!=4 or M[k]!=M[l]: continue
            if (M[i]&M[k])==0:
                H.append((i,k,j,l))
    return H

CROSS=list(product(range(5),range(5,10)))
end=monotonic()+267
def solve(M,H,secs=25):
    O=range(14); N=24
    E={e:i+1 for i,e in enumerate(combinations(range(14),2))}
    top=len(E); F=[]
    def new():
        nonlocal top
        top+=1; return top
    def edge(i,j): return E[min(i,j),max(i,j)]
    for i in O:
        xs=[edge(i,j) for j in O if i!=j]
        ca=CardEnc.atmost(xs,7-M[i].bit_count(),top_id=top,encoding=EncType.seqcounter)
        top=ca.nv; F.extend(ca.clauses)
    sq={}
    for h in H:
        w=new(); sq[h]=w
        for i,j in combinations(range(4),2):
            F.append([-w,(1 if (j-i)%2 else -1)*edge(h[i],h[j])])
    safe=[]
    for a,b in CROSS:
        guard=(1<<a)|(1<<b)
        safe.append([i for i in O if not M[i]&guard])
        F.append([w for h,w in sq.items() if all(not M[i]&guard for i in h)])
    # Preload every P6 obstruction formed by THREE fixed anchors and a
    # potential induced outside P3. Also check two-anchor/four-outsider
    # realizations lazily below.
    for y in O:
        for x,z in combinations([i for i in O if i!=y],2):
            masks=M[x]|M[y]|M[z]
            for a in bits((M[x]&~(M[y]|M[z]))|(M[z]&~(M[x]|M[y]))):
                same=31 if a<5 else 992; opp=1023^same
                if (same&~masks) and (opp&~masks):
                    F.append([-edge(x,y),-edge(y,z),edge(x,z)])
                    break
    def move(h,g):
        if h==g: return True
        if h<10 and g<10: return (h<5)!=(g<5)
        if min(h,g)<10: return bool(M[max(h,g)-10]&(1<<min(h,g)))
        return edge(h-10,g-10)
    K={(h,r):new() for h in range(N) for r in O}
    T={(h,r):new() for h in range(N) for r in O}
    for h in range(N):
        F.append([K[h,r] for r in O])
        for r in O:
            v=move(h,r+10)
            if v is True: F.append([-K[h,r]])
            elif v is not False: F.append([-K[h,r],-v])
            ws={}
            for s in O:
                if s==r: ws[s]=K[h,s]
                else:
                    w=new(); ws[s]=w
                    F.extend(([-w,edge(r,s)],[-w,K[h,s]]))
            for rs in safe: F.append([-T[h,r]]+[ws[s] for s in rs])
            for g in range(N):
                v=move(h,g)
                if v is not False:
                    F.append([-K[g,r],T[h,r]]+([] if v is True else [-v]))
    visits=0
    with Solver(name='g4',bootstrap_with=F) as S:
        stop=min(end,monotonic()+secs)
        while monotonic()<stop:
            S.conf_budget(3000)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits
            pos={v for v in S.get_model() if v>0}
            adj=[0]*N
            for i,j in combinations(range(N),2):
                v=move(i,j)
                if v is True or (v is not False and v in pos):
                    adj[i]|=1<<j; adj[j]|=1<<i
            visits+=1; added=0
            def walk(P,can):
                nonlocal added
                if len(P)==6:
                    if P[0]<P[-1]:
                        S.add_clause([(1 if j-i>1 else -1)*edge(P[i]-10,P[j]-10)
                                      for i,j in combinations(range(6),2) if min(P[i],P[j])>=10])
                        added+=1
                    return
                z=adj[P[-1]]
                for i in bits(can&z):
                    walk(P+[i],can&~z)
                    if added>=256: break
            for i in range(N):
                walk([i],((1<<N)-1)^(1<<i))
                if added>=256: break
            if not added:
                print("P6-free restricted survivor ONLY; adjacency",adj,flush=True)
                return 'survivor',visits
    return 'budget',visits

C=Counter(); ready=[]
for f in sorted(types):
    M=build(f)
    if any(len({M[i] for i in range(14) if not M[i]&((1<<a)|(1<<b))})==1
           and all(m.bit_count()==1 for m in M) for a,b in CROSS):
        C['component cover']+=1; continue
    H=squares(M)
    if any(not any(all(not M[i]&((1<<a)|(1<<b)) for i in h) for h in H)
           for a,b in CROSS):
        C['no stationary hole']+=1
    else: ready.append((f,M,H))
print("partition types",len(types),"first filters",dict(C),"kernel jobs",len(ready),flush=True)
for f,M,H in ready:
    ans,k=solve(M,H)
    C[ans]+=1
    print(f,"possible squares",len(H),ans,"models",k,flush=True)
print("totals",dict(C))
```
