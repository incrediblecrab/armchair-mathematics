```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from time import monotonic

# Exhaust invariant antichains for every group transitive on eight of the
# nine points and fixing the ninth. Also cover every group with a seven-
# point orbit: an element of order 7 is a 7-cycle fixing the other points.
# No restriction on the location of the exceptional or unshattered probe.
start = monotonic()
deadline = start + 267
def mul(p,q):
    return tuple(p[j] for j in q)
def tree(n):
    if n==1: return [(0,)]
    h=n//2
    P=tree(h)
    return [tuple(x+(1-z)*h for x in a)+tuple(x+z*h for x in b)
            for a in P for b in P for z in range(2)]
P=sorted(tree(8))
pid={p:j for j,p in enumerate(P)}
e=pid[tuple(range(8))]
T=[[pid[mul(p,q)] for q in P] for p in P]
assert len(P)==128             # v_2(8!)=7
def closure(gs):
    seen={e}
    queue=[e]
    for x in queue:
        for g in gs:
            y=T[x][g]
            if y not in seen:
                seen.add(y); queue.append(y)
    return frozenset(seen)
def gens(H):
    gs=[]; G={e}
    for x in sorted(H):
        if x not in G:
            gs.append(x); G=closure(gs)
    assert G==H
    return gs
def trans(H):
    return len({P[x][0] for x in H})==8

# Every transitive degree-8 group has a transitive Sylow 2-subgroup
# (choose one containing a Sylow subgroup of a point stabilizer).
# Up to conjugation it lies in P. Descend through all transitive maximal
# subgroups: maximal subgroups of a finite 2-group are index-two kernels.
todo=[frozenset(range(128))]
seen=set(todo); minimal=set()
for H in todo:
    gs=gens(H); proper=False
    for m in range(1,1<<len(gs)):
        chi={e:0}; queue=[e]; valid=True
        for x in queue:
            for j,g in enumerate(gs):
                y=T[x][g]; v=chi[x]^(m>>j&1)
                if y in chi:
                    if chi[y]!=v: valid=False; break
                else:
                    chi[y]=v; queue.append(y)
            if not valid: break
        if not valid: continue
        K=frozenset(x for x,b in chi.items() if not b)
        assert len(K)*2==len(H)
        if trans(K):
            proper=True
            if K not in seen: seen.add(K); todo.append(K)
    if not proper: minimal.add(H)

# Compute actual conjugacies, rather than identifying groups by order or
# abstract isomorphism. A conjugating permutation can fix point zero since
# the target group is transitive.
uncovered=set(minimal); reps=[]
while uncovered:
    H=min(uncovered,key=lambda h:(len(h),sorted(h)))
    gs=gens(H); orbit=set()
    for tail in permutations(range(1,8)):
        p=(0,)+tail
        inv=tuple(p.index(j) for j in range(8))
        conj=tuple(pid.get(mul(mul(p,P[g]),inv),-1) for g in gs)
        if -1 not in conj:
            hh=closure(conj)
            if hh in minimal: orbit.add(hh)
    assert H in orbit
    uncovered-=orbit; reps.append(H)
print("Sylow transitive subgroups, minimal ones, conjugacy class orders:",
      len(seen),len(minimal),list(map(len,reps)),flush=True)
actions=[("7-cycle",[tuple((j+t)%7 if j<7 else j for j in range(9)) for t in range(7)])]
for i,H in enumerate(reps):
    actions.append(("eight-orbit class "+str(i+1),[P[g]+(8,) for g in H]))
    print("class",i+1,"zero-based generators:",[P[g] for g in gens(H)],flush=True)

U=511; w=(252,224,189,144,84)
def subs(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x
def direct(B):
    bs=set(B)
    assert len(B)==len(bs) and all(y not in bs for x in B for y in subs(x) if x!=y)
    sh=[s for s in range(512) if len({s&x for x in B})==1<<s.bit_count()]
    h=[sum(s.bit_count()==k for s in sh) for k in range(5)]
    t=sum(s.bit_count()==4 and s not in bs and (511^s) not in bs for s in sh)
    D=sum(a*b for a,b in zip(w,h))-252*len(B)
    return D-42*t,D,h,t

class Timeout(Exception): pass
def run(label,G):
    os=[]; oi={}
    for x in range(512):
        if x in oi: continue
        O=sorted({sum(1<<p[j] for j in range(9) if x>>j&1) for p in G})
        for a in O: oi[a]=len(os)
        os.append(O)
    ev=[0]*len(os); rep=[0]*len(os)
    cw=Counter(); fw=Counter(); pad=0
    probes=[o for o in os if o[0].bit_count()<=4]
    for i,PO in enumerate(probes):
        s=PO[0]; k=s.bit_count(); ix={r:j for j,r in enumerate(subs(s))}
        b=1<<(16*i); pad|=(65536-(1<<len(ix)))<<(16*i)
        cw[w[k]*len(PO)]|=b
        if k==4:
            fw[len(PO)]|=b
            rep[oi[s]]|=b; rep[oi[U^s]]|=b
        for j,O in enumerate(os):
            ev[j]|=sum(1<<ix[r] for r in {x&s for x in O})<<(16*i)
    adj=[sum(1<<j for j,P0 in enumerate(os) if j>i and
             all(x&y not in (x,y) for x in O for y in P0)) for i,O in enumerate(os)]
    sizes=list(map(len,os)); four=sum(fw.values()); fw=list(fw.items()); cw=list(cw.items())
    # Most nodes need no individual numerical evaluation: bucket their
    # identical (shattering, representation-on-shattered-fours) signatures.
    # Within a signature only size varies; retain the largest and its mask.
    totals=0; exc=0; missingexc=0; minimum=0
    best=[None,None]; ratio=[None,None]
    cache={}
    def dfs(av,sel,hit,rp,n):
        nonlocal totals,exc,missingexc,minimum
        totals+=1
        if totals%65536==0 and monotonic()>deadline: raise Timeout
        z=hit
        for j in (8,4,2,1): z&=z>>j
        z &= lanes
        f=z&four&~rp
        if f:
            exc+=1
            missing=(z&four)!=four
            missingexc+=missing
        else: missing=False
        key=(z,f)
        record=cache.get(key)
        if record is None:
            cost=sum(c*(z&m).bit_count() for c,m in cw)
            t=sum(c*(f&m).bit_count() for c,m in fw)
            bn=-1
        else:
            cost,t,bn=record
        if n>bn:
            cache[key]=(cost,t,n)
            D=cost-252*n; val=D-42*t
            minimum=min(minimum,val)
            if val<0:
                B=sorted(y for i,O in enumerate(os) if sel>>i&1 for y in O)
                v,d,h,tt=direct(B)
                assert (v,d,tt)==(val,D,t)
                print("CREDIT COUNTEREXAMPLE:",B,n,h,t,val,flush=True)
                raise SystemExit
            if f:
                for k in range(1+int(missing)):
                    if best[k] is None or val<best[k][0]: best[k]=(val,sel)
                    if ratio[k] is None or D*ratio[k][1]<ratio[k][0]*t:
                        ratio[k]=(D,t,sel)
        while av:
            b=av&-av; av^=b; j=b.bit_length()-1
            dfs(av&adj[j],sel|b,hit|ev[j],rp|rep[j],n+sizes[j])
    lanes=sum(1<<(16*j) for j in range(len(probes)))
    status="EXHAUSTED"
    try: dfs((1<<len(os))-1,0,pad,0,0)
    except Timeout: status="PARTIAL"
    print(label,status,"mask orbits,antichains,exceptional,exceptional-and-missing,global min:",
          len(os),totals,exc,missingexc,minimum,flush=True)
    for k in range(2):
        for tag,rec in (("slack",best[k]),("ratio",ratio[k])):
            if not rec: continue
            sel=rec[-1]
            seeds=[O[0] for j,O in enumerate(os) if sel>>j&1]
            B=sorted(x for j,O in enumerate(os) if sel>>j&1 for x in O)
            v,d,h,t=direct(B)
            assert t and (not k or h[4]<126)
            assert (v==rec[0] if tag=="slack" else (d,t)==rec[:2])
            print("  missing required",bool(k),"min",tag,"orbit seeds,size,h,t,scaled slack,6D9/t:",
                  seeds,len(B),h,t,v,str(Fraction(d,42*t)),flush=True)
    return status
for name,G in actions:
    if run(name,G)!="EXHAUSTED": break
else:
    print("CERTIFIED all seven-orbit and eight-orbit actions.",flush=True)
print("elapsed seconds",round(monotonic()-start,1),flush=True)
```
