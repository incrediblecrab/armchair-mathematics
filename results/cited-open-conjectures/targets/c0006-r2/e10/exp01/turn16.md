```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

end = monotonic() + 278
R = list(range(15))
B = list(range(15,27))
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
                if min(x,y)<0: inc.append(max(x,y)+1)
                else: mask |= 1<<idx[x,y]
            lo=s[j-1]+1 if j else 0
            hi=s[j] if j<len(s) else 15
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
    for g in range(16):
        main=[c for c,gs in common.items() if gs>>g&1]
        main.extend((-a-1,-b-1) for a in range(g) for b in range(g,15))
        for later in (False,True):
            clauses=main+([c for c,gs in extra.items() if gs>>g&1] if later else [])
            with Solver(name='m22',bootstrap_with=clauses) as s:
                if not s.solve(): cond[g,later]=None; continue
                model=set(s.get_model()); unit=[]
                for a in range(1,16):
                    x=a if a in model else -a
                    if not s.solve(assumptions=[-x]): unit.append(x)
                fixed=set(map(abs,unit))
                cond[g,later]=[(x,) for x in unit]+[c for c in clauses if
                                                     all(abs(x) not in fixed for x in c)]
    return red,must,cond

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
    @lru_cache(None)
    def or_gate(xs):
        z=var()
        for x in xs: add(-x,z)
        add(-z,*xs)
        return z
    def either(xs):
        xs=tuple(sorted(set(x for x in xs if x!=-T)))
        if T in xs or any(-x in xs for x in xs): return T
        if not xs: return -T
        if len(xs)==1: return xs[0]
        return or_gate(xs)
    def both(x,y): return -either((-x,-y))
    gaps=[]
    for t,b in enumerate(B):
        gs=[g for g in range(16) if cond[g,t>0] is not None
            and (g==15 if t>=6 else (t>0 or g<=11))]
        row={g:var() for g in gs} if len(gs)!=1 else {gs[0]:T}
        add(*row.values())
        for x,y in combinations(row.values(),2): add(-x,-y)
        if t:
            for g,x in row.items(): add(-x,*[y for h,y in gaps[-1].items() if h<=g])
        gaps.append(row)
    lt={}
    for a,b in combinations(U,2):
        lt[a,b]=T if b<15 or a>=15 else either(y for g,y in gaps[b-15].items() if a<g)
        lt[b,a]=-lt[a,b]
    E={}
    for a,b in combinations(U,2):
        if b<15 and not(red>>idx[a,b]&1): x=-T
        elif b<15 and must>>idx[a,b]&1: x=T
        else: x=var()
        E[a,b]=E[b,a]=x
    for t,b in enumerate(B):
        for g,y in gaps[t].items():
            for c in cond[g,t>0]:
                add(-y,*[E[abs(h)-1,b] if h>0 else -E[abs(h)-1,b] for h in c])

    # Exact redundant clauses: take seven members of either guaranteed
    # blue clique in R, plus two distinct blue neighbours of 28. The two
    # insertion positions determine the AP9; their guards do not need
    # to specify any of the other ten blue-neighbour positions.
    extra=set()
    for bit in (0,1):
        clique=[i for i in R if (w>>i&1)==bit]
        for s in combinations(clique,7):
            places={}
            for t,b in enumerate(B):
                for i in range(8):
                    h=either(y for g,y in gaps[t].items() if sum(a<g for a in s)==i)
                    if h!=-T: places[b,i]=h
            for b,c in combinations(B,2):
                for i in range(8):
                    h=places.get((b,i))
                    if h is None: continue
                    for j in range(i,8):
                        k=places.get((c,j))
                        if k is None: continue
                        seq=s[:i]+(b,)+s[i:j]+(c,)+s[j:]
                        clause={-h,-k}|{E[seq[x],seq[y]] for x,y in paths[9]}
                        clause.discard(-T)
                        if T not in clause: extra.add(tuple(sorted(clause)))
    cl.extend(map(list,sorted(extra)))

    side={ab:var() for ab in combinations(U,2)}
    for a,b,c in combinations(U,3):
        if c<15 or a>=15: ori=T
        elif b<15: ori=either(y for g,y in gaps[c-15].items() if g<=a or g>b)
        else: ori=either((lt[a,b],lt[c,a]))
        for z,h,k in ((side[a,c],E[a,b],E[b,c]),(-side[a,b],E[a,c],E[b,c]),
                      (-side[b,c],E[a,b],E[a,c])):
            add(-h,-k,-ori,z); add(-h,-k,ori,-z)
    X={(i,j):both(lt[i,j],-E[i,j]) for i in U for j in U if i!=j and lt[i,j]!=-T}
    for k in range(3,10):
        left=k%2==1; new={}
        for anchor in U:
            us=[u for u in U if u!=anchor and (lt[u,anchor] if left else lt[anchor,u])!=-T]
            child={t:X.get((t,anchor) if left else (anchor,t),-T) for t in us}
            child={t:x for t,x in child.items() if x!=-T}
            if not child: continue
            G={u:var() for u in us}
            for ranks in (R,B):
                vs=[u for u in ranks if u in G]
                if not left: vs.reverse()
                for u,v in zip(vs,vs[1:]):
                    add(-G[v],G[u]); add(-child.get(v,-T),G[u])
            for t,x in child.items():
                for u in (B if t<15 else R):
                    if u in G: add(-x,-(lt[u,t] if left else lt[t,u]),G[u])
            for u in us:
                i,j=(u,anchor) if left else (anchor,u)
                if E[i,j]==T: continue
                if k==9 or (k==7 and i in B[1:]):
                    add(-lt[i,j],E[i,j],-G[u])
                    if k==9: continue
                z=var(); add(-lt[i,j],E[i,j],-G[u],z); new[i,j]=z
        X=new
    or_gate.cache_clear()
    return cl,top,E,gaps,len(extra)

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

def cert(E,gaps,model):
    pos=set(model)
    g=[next(k for k,y in row.items() if y in pos) for row in gaps]
    order=[]
    for a in range(16):
        order.extend(b for b,h in zip(B,g) if h==a)
        if a<15: order.append(a)
    r={(i+1,j+1):E[a,b] in pos for i,a in enumerate(order) for j,b in enumerate(order) if i<j}
    for i,a in enumerate(order,1): r[i,28]=a<15
    r[1,2]=False
    q=next(i for i in range(1,28) if not r[i,28])
    for i in range(max(q+1,3),28):
        r[i,28]=any(not(r[i,g] or r[b,g] or r[b,f] or r[c,f] or r[c,e] or r[d,e])
                    for b,c,d,e,f,g in combinations(range(i+1,28),6))
    V=range(1,29)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    p=next((j for j in range(8,29) if not r[2,j] and any(
        not(r[a,j] or r[a,e] or r[b,e] or r[b,d] or r[c,d])
        for a,b,c,d,e in combinations(range(3,j),5))),None)
    print("q,p",q,p,"ROWS"," ".join(f"{z:x}" for z in rows),
          "red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

todo=[int(x,16) for x in
      "76c0 7780 7d41 7d44 7d60 7e50 7e80 7e82 7d80 7e81 7ea0 7f20 7ec0 7f00 7f40 7f80".split()]
checked=[]; manifest=sha256(); count=0
for w in todo:
    if monotonic()>end-9: break
    cl,top,E,gaps,nextra=build(w)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.2,min(22,end-monotonic()-4)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print(f"{w:04x} pair-of-insertions clauses",nextra,
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            cert(E,gaps,s.get_model()); break
        if ans is False:
            pr=s.get_proof(); st,k=check(cl,pr,min(end,monotonic()+34))
            print("audit",st,k,flush=True)
            if st=="NOT-RUP": raise RuntimeError((w,k))
            if st=="CHECKED":
                checked.append(w); count+=k
                manifest.update(f"{w:04x} {top} {len(cl)} {k}\n".encode())
                for line in pr: manifest.update((line+"\n").encode())
            del pr
print("New checked words:",' '.join(f"{w:04x}" for w in checked),
      "RUP additions",count,"aggregate",manifest.hexdigest(),flush=True)
print("All degree-15 words still lacking a checked exclusion:",
      ' '.join(f"{w:04x}" for w in todo if w not in checked),flush=True)
```
