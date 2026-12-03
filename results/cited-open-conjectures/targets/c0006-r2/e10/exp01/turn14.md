```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

end = monotonic()+278
D,M,N = 15,6,27
R = list(range(D))
B = list(range(D,N))
U = R+B
rr = list(combinations(R,2))
idx = {ab:i for i,ab in enumerate(rr)}
paths = {9:[(0,8),(1,8),(1,7),(2,7),(2,6),(3,6),(3,5),(4,5)],
         7:[(0,6),(1,6),(1,5),(2,5),(2,4),(3,4)],
         4:[(0,1),(1,2),(2,3),(0,3)]}
masks = [sum(1<<idx[s[a],s[b]] for a,b in paths[9]) for s in combinations(R,9)]

def catalogue(k):
    out={}
    for s in combinations(R,k-1):
        for j in ((0,) if k==7 else range(k)):
            t=s[:j]+(-1,)+s[j:]
            mask=0; inc=[]
            for a,b in paths[k]:
                x,y=t[a],t[b]
                if x<0 or y<0: inc.append(max(x,y)+1)
                else: mask |= 1<<idx[x,y]
            lo=s[j-1]+1 if j else 0
            hi=s[j] if j<len(s) else D
            key=mask,tuple(sorted(inc))
            out[key]=out.get(key,0)|(((1<<(hi-lo+1))-1)<<lo)
    return [(m,c,g) for (m,c),g in out.items()]

cat={k:catalogue(k) for k in (4,7,9)}

def local(w):
    red=sum(1<<i for i,(a,b) in enumerate(rr) if not(w>>a&1) and w>>b&1)
    must=0
    for m in masks:
        h=red&m
        assert h
        if not h&(h-1): must|=h
    common={}; extra={}
    for k,out in ((4,common),(9,common),(7,extra)):
        for mask,c,g in cat[k]:
            if k==4:
                if mask&must!=mask: continue
                c=tuple(-x for x in c)
            elif red&mask: continue
            out[c]=out.get(c,0)|g
    cond={}
    for g in range(D+1):
        main=[c for c,gs in common.items() if gs>>g&1]
        main += [(-a-1,-b-1) for a in range(g) for b in range(g,D)]
        for later in (False,True):
            clauses=main+([c for c,gs in extra.items() if gs>>g&1] if later else [])
            with Solver(name='m22',bootstrap_with=clauses) as s:
                if not s.solve(): cond[g,later]=None; continue
                model=set(s.get_model()); unit=[]
                for a in range(1,D+1):
                    x=a if a in model else -a
                    if not s.solve(assumptions=[-x]): unit.append(x)
                fixed=set(map(abs,unit))
                cond[g,later]=[(x,) for x in unit]+[c for c in clauses if
                                                     all(abs(x) not in fixed for x in c)]
    return red,must,cond

# Work directly on the two merged rank lists R and B. Edge variables have
# fixed rank endpoints: no physical-edge multiplexers. This searches a
# superset of the normalized, finite-p branches. In particular we need not
# demand a witness AP7 for every red neighbour after q to certify UNSAT.
def build(w):
    red,must,cond=local(w)
    T=1; cl=[[T]]; top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def either(xs):
        xs=list(dict.fromkeys(x for x in xs if x!=-T))
        if T in xs or any(-x in xs for x in xs): return T
        if not xs: return -T
        if len(xs)==1: return xs[0]
        z=var()
        for x in xs: add(-x,z)
        add(-z,*xs)
        return z
    def both(x,y):
        return -either((-x,-y))
    gaps=[]
    for t,b in enumerate(B):
        G=[g for g in range(D+1) if cond[g,t>0] is not None
           and (g==D if t>=M else (t>0 or g<=11))]
        row={g:var() for g in G} if len(G)!=1 else {G[0]:T}
        add(*row.values())
        for x,y in combinations(row.values(),2): add(-x,-y)
        if t:
            for g,x in row.items():
                add(-x,*[y for h,y in gaps[-1].items() if h<=g])
        gaps.append(row)
    lt={}
    for a,b in combinations(U,2):
        if b<D or a>=D: lt[a,b]=T
        else: lt[a,b]=either(y for g,y in gaps[b-D].items() if a<g)
        lt[b,a]=-lt[a,b]
    E={}
    for a,b in combinations(U,2):
        x=var()
        if b<D:
            bit=1<<idx[a,b]
            if not red&bit: x=-T
            elif must&bit: x=T
        E[a,b]=E[b,a]=x
    for t,b in enumerate(B):
        for g,y in gaps[t].items():
            for c in cond[g,t>0]:
                add(-y,*[E[abs(h)-1,b] if h>0 else -E[abs(h)-1,b] for h in c])

    side={ab:var() for ab in combinations(U,2)}
    for a,b,c in combinations(U,3):
        if c<D or a>=D: ori=T
        elif b<D:
            ori=either(y for g,y in gaps[c-D].items() if g<=a or g>b)
        else:
            # a is outside the open interval from B_b to B_c exactly
            # when a,b,c occur in positive cyclic order.
            ori=either((lt[a,b],lt[c,a]))
        for z,h,k in ((side[a,c],E[a,b],E[b,c]),(-side[a,b],E[a,c],E[b,c]),
                      (-side[b,c],E[a,b],E[a,c])):
            add(-h,-k,-ori,z); add(-h,-k,ori,-z)

    # Q2,L3,Q4,L5,Q6,L7,Q8,L9: exact endpoint witnesses are propagated
    # only forward. For a fixed anchor, G[u] means a shorter path can
    # be continued past u. OR-propagation along each rank list shares
    # all same-type comparisons.
    X={(i,j):both(lt[i,j],-E[i,j]) for i in U for j in U if i!=j and lt[i,j]!=-T}
    for k in range(3,10):
        left=k%2==1
        new={}
        for anchor in U:
            targets=[u for u in U if u!=anchor and
                     (lt[u,anchor] if left else lt[anchor,u])!=-T]
            child={t:X.get((t,anchor) if left else (anchor,t),-T) for t in targets}
            child={t:x for t,x in child.items() if x!=-T}
            if not child: continue
            G={u:var() for u in targets}
            for ranks in (R,B):
                us=[u for u in ranks if u in G]
                if not left: us.reverse()
                for u,v in zip(us,us[1:]):
                    add(-G[v],G[u]); add(-child.get(v,-T),G[u])
            for t,x in child.items():
                for u in (B if t<D else R):
                    if u in G: add(-x,-(lt[u,t] if left else lt[t,u]),G[u])
            for u in targets:
                i,j=(u,anchor) if left else (anchor,u)
                if E[i,j]==T: continue
                if k==9 or (k==7 and i in B[1:]):
                    add(-lt[i,j],E[i,j],-G[u])
                    if k==9: continue
                z=var()
                add(-lt[i,j],E[i,j],-G[u],z)
                new[i,j]=z
        X=new
    return cl,top,T,E,gaps

def cert(E,gaps,T,model):
    pos=set(model)
    g=[next(k for k,y in row.items() if y in pos) for row in gaps]
    order=[]
    for a in range(D+1):
        order.extend(b for b,h in zip(B,g) if h==a)
        if a<D: order.append(a)
    r={(i+1,j+1):E[a,b] in pos for i,a in enumerate(order) for j,b in enumerate(order) if i<j}
    for i,a in enumerate(order,1): r[i,28]=a<D
    r[1,2]=False
    q=next(i for i in range(1,28) if not r[i,28])
    for i in range(max(q+1,3),28):
        r[i,28]=any(not(r[i,g] or r[b,g] or r[b,f] or r[c,f] or r[c,e] or r[d,e])
                    for b,c,d,e,f,g in combinations(range(i+1,28),6))
    U1=range(1,29)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(U1,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(U1,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in U1]
    p=next((j for j in range(8,29) if not r[2,j] and any(
        not(r[a,j] or r[a,e] or r[b,e] or r[b,d] or r[c,d])
        for a,b,c,d,e in combinations(range(3,j),5))),None)
    print("q,p",q,p,"ROWS"," ".join(f"{z:x}" for z in rows),
          "red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

def check(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-u for u in c])
            if ok: return "NOT-RUP",k
            k+=1
            if not c: return "CHECKED",k
            v.add_clause(c)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

todo=[int(x,16) for x in """7560 76a0 76c0 7740 7780 7aa1 7ac0 7b40 7b41
7b50 7b60 7b80 7b81 7ba0 7bc0 7ca0 7cc0 7cc1 7d40 7d41 7d42 7d44 7d50 7d60
7d80 7d81 7d82 7d84 7d88 7d90 7da0 7dc0 7e20 7e40 7e41 7e42 7e50 7e60 7e80
7e81 7e82 7e88 7e90 7ea0 7ec0 7f00 7f01 7f02 7f04 7f10 7f20 7f40 7f80""".split()]
checked=[]; manifest=sha256(); count=0
for i in range(len(todo)):
    if monotonic()>end-9: break
    w=todo[(17*i)%len(todo)]
    cl,top,T,E,gaps=build(w)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.2,min(6,end-monotonic()-3)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        if ans:
            cert(E,gaps,T,s.get_model()); break
        if ans is None:
            print(f"{w:04x} UNKNOWN",s.accum_stats()["conflicts"],flush=True); continue
        pr=s.get_proof(); st,k=check(cl,pr,min(end,monotonic()+12))
        print(f"{w:04x}",st,k,flush=True)
        if st=="NOT-RUP": raise RuntimeError((w,k))
        if st=="CHECKED":
            checked.append(w); count+=k
            manifest.update(f"{w:04x} {top} {len(cl)} {k}\n".encode())
            for line in pr: manifest.update((line+"\n").encode())
        del pr
print("New checked degree-15 words:",' '.join(f"{w:04x}" for w in sorted(checked)),
      "additions",count,"aggregate",manifest.hexdigest(),flush=True)
```
