```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

end = monotonic() + 278
R = list(range(15))
B = list(range(15,27))
U = R+B
rr = {ab:i for i,ab in enumerate(combinations(R,2))}
paths = {4:((0,1),(1,2),(2,3),(0,3)),
         7:((0,6),(1,6),(1,5),(2,5),(2,4),(3,4)),
         9:((0,8),(1,8),(1,7),(2,7),(2,6),(3,6),(3,5),(4,5))}
masks = [sum(1<<rr[s[a],s[b]] for a,b in paths[9]) for s in combinations(R,9)]

def catalogue(k):
    out={}
    for s in combinations(R,k-1):
        for j in ((0,) if k==7 else range(k)):
            t=s[:j]+(-1,)+s[j:]
            mask=0; inc=[]
            for a,b in paths[k]:
                x,y=t[a],t[b]
                if min(x,y)<0: inc.append(max(x,y)+1)
                else: mask |= 1<<rr[x,y]
            lo=s[j-1]+1 if j else 0
            hi=s[j] if j<len(s) else 15
            key=mask,tuple(sorted(inc))
            out[key]=out.get(key,0)|(((1<<(hi-lo+1))-1)<<lo)
    return list(out.items())

cat={k:catalogue(k) for k in paths}
# Independently evaluate each local 2-CNF on all 32,768 assignments.
univ=(1<<(1<<15))-1
truth={}
for a in range(15):
    run=1<<a
    bits=(univ//((1<<(2*run))-1))*(((1<<run)-1)<<run)
    truth[a+1]=bits; truth[-a-1]=univ^bits

def local(w):
    red=sum(1<<i for (a,b),i in rr.items() if not(w>>a&1) and w>>b&1)
    must=0
    for m in masks:
        h=red&m
        assert h
        if not h&(h-1): must|=h
    common={}; extra={}
    for k,out in ((4,common),(9,common),(7,extra)):
        for (m,c),gs in cat[k]:
            if k==4:
                if m&must!=m: continue
                c=tuple(-x for x in c)
            elif red&m: continue
            out[c]=out.get(c,0)|gs
    cond={}
    for g in range(16):
        main=[c for c,gs in common.items() if gs>>g&1]
        main.extend((-a-1,-b-1) for a in range(g) for b in range(g,15))
        for later in (False,True):
            clauses=main+([c for c,gs in extra.items() if gs>>g&1] if later else [])
            valid=univ
            for c in clauses:
                allowed=0
                for x in c: allowed |= truth[x]
                valid &= allowed
            if not valid:
                cond[g,later]=None
                continue
            units=[x for x in truth if not valid&truth[-x]]
            fixed=set(map(abs,units))
            cond[g,later]=[(x,) for x in units]+[c for c in clauses if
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
    def og(xs):
        z=var()
        for x in xs: add(-x,z)
        add(-z,*xs)
        return z
    def either(xs):
        xs=tuple(sorted(set(x for x in xs if x!=-T)))
        if T in xs or any(-x in xs for x in xs): return T
        if not xs: return -T
        if len(xs)==1: return xs[0]
        return og(xs)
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
        if b<15 and not(red>>rr[a,b]&1): x=-T
        elif b<15 and must>>rr[a,b]&1: x=T
        else: x=var()
        E[a,b]=E[b,a]=x
    for t,b in enumerate(B):
        for g,y in gaps[t].items():
            for c in cond[g,t>0]:
                add(-y,*[E[abs(h)-1,b] if h>0 else -E[abs(h)-1,b] for h in c])
    for k in (9,7):
        clauses=set()
        for bit in (0,1):
            clique=[a for a in R if (w>>a&1)==bit]
            for s in combinations(clique,k-2):
                places={}
                for t,b in enumerate(B):
                    for i in range(k-1):
                        z=either(y for g,y in gaps[t].items() if sum(a<g for a in s)==i)
                        if z!=-T: places[b,i]=z
                for b,c in combinations(B if k==9 else B[1:],2):
                    for i in (range(k-1) if k==9 else (0,)):
                        if (b,i) not in places: continue
                        for j in range(i,k-1):
                            if (c,j) not in places: continue
                            seq=s[:i]+(b,)+s[i:j]+(c,)+s[j:]
                            clause={-places[b,i],-places[c,j]}|{E[seq[x],seq[y]] for x,y in paths[k]}
                            clause.discard(-T)
                            if T not in clause: clauses.add(tuple(sorted(clause)))
        cl.extend(map(list,sorted(clauses)))
    side={ab:var() for ab in combinations(U,2)}
    for a,b,c in combinations(U,3):
        if c<15 or a>=15: ori=T
        elif b<15: ori=either(y for g,y in gaps[c-15].items() if g<=a or g>b)
        else: ori=either((lt[a,b],lt[c,a]))
        for z,h,k in ((side[a,c],E[a,b],E[b,c]),(-side[a,b],E[a,c],E[b,c]),
                      (-side[b,c],E[a,b],E[a,c])):
            add(-h,-k,-ori,z); add(-h,-k,ori,-z)
    X={(i,j):-either((-lt[i,j],E[i,j])) for i in U for j in U if i!=j and lt[i,j]!=-T}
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
    og.cache_clear()
    return cl,top,E,gaps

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

def check(cl,proof,deadline):
    # Rebuild periodically from the original clauses plus still-active,
    # already verified additions. Retaining short deleted clauses is safe.
    active={}; k=0; rebuild=0
    v=Solver(name="m22",bootstrap_with=cl)
    try:
        for line in proof+["0"]:
            deleting=line.startswith("d ")
            c=list(map(int,(line[2:] if deleting else line).split()))
            assert c.pop()==0
            key=tuple(sorted(c))
            if deleting:
                if len(c)>3: active.pop(key,None)
                continue
            ok,_=v.propagate(assumptions=[-x for x in c])
            if ok: return "NOT-RUP",k+1,rebuild
            k+=1
            if not c: return "CHECKED-EMPTY",k,rebuild
            v.add_clause(c); active[key]=c
            if k%8192==0:
                if monotonic()>deadline: return "CHECK-TIMEOUT",k,rebuild
                v.delete(); v=Solver(name="m22",bootstrap_with=cl)
                v.append_formula(active.values())
                rebuild+=1
    finally:
        v.delete()
    return "NO-EMPTY",k,rebuild

assert check([[1,2],[-1],[-2]],[],end)[0]=="CHECKED-EMPTY"
assert check([[1,2],[-1]],[],end)[0]=="NOT-RUP"
done=[]
for w in (0x7f40,0x7f80):
    if monotonic()>end-8: break
    cl,top,E,gaps=build(w)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.2,min(34,end-monotonic()-4)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print(f"word {w:04x}",{True:'SAT',False:'UNSAT',None:'UNKNOWN'}[ans],
              "conflicts",s.accum_stats()['conflicts'],flush=True)
        if ans:
            cert(E,gaps,s.get_model()); break
        if ans is False:
            pr=s.get_proof()
            ch=sha256(f"p cnf {top} {len(cl)}\n".encode())
            for c in cl: ch.update((" ".join(map(str,c))+" 0\n").encode())
            ph=sha256()
            for line in pr: ph.update((line+"\n").encode())
            ts=monotonic()
            result=check(cl,pr,min(end,ts+113) if not done else end)
            print("audit",result,"seconds",round(monotonic()-ts,2),
                  "CNF",ch.hexdigest(),"proof",ph.hexdigest(),flush=True)
            if result[0]=="CHECKED-EMPTY": done.append(w)
            del pr
print("Degree 15 checked word coverage:",137+len(done),"of 139",flush=True)
```
