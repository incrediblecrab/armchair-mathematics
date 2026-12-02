```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, isqrt, prod

# At the first failing rank, test actual hyperplane prefixes, not just
# truncations. The score for a rank-three simplification is a generic
# score plus one correction per exceptional line (at least three points).
s, p, B = 6, 9, 1 << 64
patterns = ((3,), (2,1), (1,2), (1,1,1))
Q = 1 << 96
v = isqrt(126*Q*Q)
intervals = [((13*Q-v-1)//43,(13*Q-v+42)//43),
             ((13*Q+v)//43,(13*Q+v+43)//43)]
LOW = [[(-1)**(i+j)*(lo if (i+j)%2==0 else hi)**i*Q**(3-i)
        for i in range(4)] for j,(lo,hi) in enumerate(intervals,1)]

def profile(ds,h):
    layers=[1]*s
    for pos,d in zip(h,ds):
        layers[pos-1]+=d
    D,A,n=[1],[0],layers[0]
    for b in layers[1:]:
        n+=b
        tail,left=sum(D)+sum(A),0
        nd,na=[],[]
        for j in range(1,n-b+2):
            c=comb(n-j,b-1)
            nd.append(c*tail)
            na.append(c*left*B)
            if j<=len(D):
                left+=D[j-1]
                tail-=D[j-1]+A[j-1]
        D,A=nd,na
    bymin=[d+a for d,a in zip(D,A)]
    v,total=sum(bymin),0
    fac=prod(factorial(i) for i in layers)
    row=[]
    for t in range(n+1):
        total+=v
        u=total
        c=[]
        for _ in range(4):
            c.append((u%B)*fac)
            u//=B
        assert not u
        row.extend(sum(a*b for a,b in zip(w,c)) for w in LOW)
        if t<len(bymin):
            v-=bymin[t]
    return tuple(row)

shapes = {ds:{h:profile(ds,h) for h in combinations(range(1,s+1),len(ds))}
          for ds in patterns}
Z=(0,)*20
def add(a,b,m=1):
    return tuple(u+m*v for u,v in zip(a,b))

@cache
def block(ds,delta):
    extras=[n-d-1 for n,d in zip(delta,ds)]
    if min(extras)<0:
        return Z
    result=Z
    for h,row in shapes[ds].items():
        used=0
        w=factorial(p-sum(delta))
        for j,(pos,e) in enumerate(zip(h,extras),1):
            slots=pos-j-used
            if slots<e:
                w=0
                break
            w*=comb(slots,e)*factorial(e)
            used+=e
        if w:
            result=add(result,row,w)
    return result

def elem(a,k):
    return sum(prod(v) for v in combinations(a,k))

def partitions(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

def line_score(q,weights):
    ell=sum(weights)
    outer=comb(q-ell,2)
    res=add(Z,block((1,2),(q-ell,ell)),outer*elem(weights,3))
    for a in weights:
        v=outer*comb(ell-a,2)*comb(a,2)
        if v:
            res=add(res,block((1,1,1),(q-ell,ell-a,a)),v)
    return res

def generic(ws):
    q=sum(ws)
    res=add(Z,block((3,),(q,)),elem(ws,4))
    for i,a in enumerate(ws):
        res=add(res,block((2,1),(q-a,a)),comb(a,2)*elem(ws[:i]+ws[i+1:],3))
    for u in combinations(ws,2):
        res=add(res,line_score(q,u))
    return res

@cache
def correction(q,ws):
    ell=sum(ws)
    # A formerly spanning 4-circuit is lost iff it has at least three
    # distinct points on this line. Distinct exceptional lines can't
    # both spoil a given quadruple.
    res=add(line_score(q,ws),block((3,),(q,)),
            -(elem(ws,3)*(q-ell)+elem(ws,4)))
    for u in combinations(ws,2):
        res=add(res,line_score(q,u),-1)
    for i,a in enumerate(ws):
        # In Q/i, the other points on this line merge to one parallel class.
        other=ws[:i]+ws[i+1:]
        lost=elem(other,2)*(q-ell)+elem(other,3)
        res=add(res,block((2,1),(q-a,a)),-comb(a,2)*lost)
    return res

def direct(ws,lines):
    # Independent hyperplane calculation from maximal flat chains of Q*.
    cols=[i for i,a in enumerate(ws) for _ in range(a)]+[-1]*(p-sum(ws))
    E=(1<<p)-1
    pointsets=[frozenset(cols[i] for i in range(p) if m>>i&1)-{-1}
               for m in range(E+1)]
    lines=[frozenset(u) for u in lines]
    qr=[min(len(u),2 if any(u<=L for L in lines) else 3) for u in pointsets]
    N=[m.bit_count()+qr[E^m]-3 for m in range(E+1)]
    flats=[[] for _ in range(7)]
    for m in range(E+1):
        if all(N[m|1<<i]>N[m] for i in range(p) if not m>>i&1):
            flats[N[m]].append(m)
    hist=Counter()
    def visit(m,i,ds,h):
        if i==s:
            hist[ds,h]+=1
            return
        for b in flats[i+1]:
            if b&m==m:
                d=(b^m).bit_count()-1
                visit(b,i+1,ds+((d,) if d else ()),h+((i+1,) if d else ()))
    visit(0,0,(),())
    out=Z
    for (ds,h),m in hist.items():
        out=add(out,shapes[ds][h],m)
    return out

fano=[(i-1,j-1,(i^j)-1) for i in range(1,8) for j in range(i+1,8) if (i^j)>j]
for ws,ls in [((2,2,5),[]), ((1,1,2,1,1,1,1,1),[(0,1,2),(0,3,4),(1,3,5)]),
              ((2,1,1,1,1,1,1),fano),((1,)*9,[(0,1,2,3,4,5,6)])]:
    g=generic(ws)
    for line in ls:
        g=add(g,correction(sum(ws),tuple(ws[i] for i in line)))
    assert g==direct(ws,ls)
print("additive signed score agrees with all 20 direct prefix evaluations on 4 lattices",flush=True)

# For each score, bound the adverse line corrections by charging pairs.
# Distinct exceptional lines in a simple rank-three matroid share no pair.
# If the first bound is too loose, retain only the negative corrections
# and solve the resulting weighted pair packing exactly (or certify a
# fractional dual first). None of these relaxations assumes realizability.
counts=Counter()
unresolved=[]
def cover(costs,edges,base):
    # Integer dual construction. An edge price is at least the largest
    # equal-share demand on it; then greedily remove any excess price.
    loads=[0]*edges
    for cost,idx in costs:
        v=(cost+len(idx)-1)//len(idx)
        for e in idx:
            loads[e]=max(loads[e],v)
    if sum(loads)<base:
        return "equal-share"
    inc=[[] for _ in loads]
    for i,(cost,idx) in enumerate(costs):
        for e in idx:
            inc[e].append(i)
    for order in (sorted(range(edges),key=loads.__getitem__,reverse=True),
                  sorted(range(edges),key=loads.__getitem__),
                  list(range(edges))[::-1]):
        trial=loads[:]
        slack=[sum(trial[e] for e in idx)-cost for cost,idx in costs]
        for e in order:
            dec=min([trial[e]]+[slack[i] for i in inc[e]])
            trial[e]-=dec
            for i in inc[e]:
                slack[i]-=dec
        if sum(trial)<base:
            return "reduced dual"
    return None

for q in range(3,10):
    for ws in partitions(q):
        n=len(ws)
        if n<3 or ws[-1]+ws[-2]>q-2:
            continue
        base=generic(ws)
        assert min(base)>0
        edges={u:i for i,u in enumerate(combinations(range(n),2))}
        choices=[]
        for k in range(3,n):
            for line in combinations(range(n),k):
                v=tuple(ws[i] for i in line)
                if sum(v)>q-2:
                    continue
                choices.append((correction(q,v),
                                [edges[e] for e in combinations(line,2)]))
        counts["weight partitions"]+=1
        for i,b in enumerate(base):
            costs=[(-row[i],idx) for row,idx in choices if row[i]<0]
            cert=cover(costs,len(edges),b)
            if cert:
                counts[cert]+=1
            else:
                unresolved.append((ws,i//2,i%2+1,len(costs)))
print("all rank-7 actual hyperplane prefix test, counts",dict(counts))
print("uncertified scores",len(unresolved),unresolved[:40])
```
