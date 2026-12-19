```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

end = monotonic() + 285
R = list(range(15))
B = list(range(15,27))
U = R+B
rr = {ab:i for i,ab in enumerate(combinations(R,2))}
paths = {4:((0,1),(1,2),(2,3),(0,3)),
         7:((0,6),(1,6),(1,5),(2,5),(2,4),(3,4)),
         9:((0,8),(1,8),(1,7),(2,7),(2,6),(3,6),(3,5),(4,5))}
masks = [sum(1<<rr[s[a],s[b]] for a,b in paths[9]) for s in combinations(R,9)]

def counts(r,n):
    V=range(1,n+1)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    return sum(r.values()),mc,ap

def normalize(r,n):
    r[1,2]=False
    q=next(i for i in range(1,n) if not r[i,n])
    for i in range(max(q+1,3),n):
        r[i,n]=any(not(r[i,g] or r[b,g] or r[b,f] or r[c,f] or r[c,e] or r[d,e])
                   for b,c,d,e,f,g in combinations(range(i+1,n),6))
    p=next((j for j in range(8,n+1) if not r[2,j] and any(
        not(r[a,j] or r[a,e] or r[b,e] or r[b,d] or r[c,d])
        for a,b,c,d,e in combinations(range(3,j),5))),None)
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,n+1)) for i in range(1,n+1)]
    return q,p,rows

w27=[int(s,16) for s in "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
r27={(i,j):(w27[i-1]>>(j-i-1))&1 for i,j in combinations(range(1,28),2)}
q,p,rows=normalize(r27,27)
cal=counts(r27,27)
assert (q,p,cal)==(1,8,(190,0,0))
print("Normalized lower certificate: q,p,d_R(27)",q,p,sum(r27[i,27] for i in range(1,27)),
      "red,MC4,AP9",cal,"ROWS"," ".join(f"{r:x}" for r in rows),flush=True)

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
    q,p,rows=normalize(r,28)
    cc=counts(r,28)
    print("q,p",q,p,"ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",cc,flush=True)
    assert cc[1:]==(0,0)

def monotone_rup(cl,proof,deadline):
    # No deletions and no rebuilding: retain every verified implication,
    # including clauses a solver may have simplified using root assignments.
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        prop=v.propagate
        insert=v.add_clause
        for line in proof:
            if line.startswith("d "): continue
            a=list(map(int,line.split()))
            assert a.pop()==0
            ok,_=prop(assumptions=[-x for x in a])
            if ok: return "NOT-RUP",k+1
            k+=1
            if not a: return "CHECKED-EMPTY",k
            insert(a)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k
        ok,_=prop()
        return ("NO-EMPTY",k) if ok else ("CHECKED-EMPTY",k+1)

assert monotone_rup([[1,2],[-1],[-2]],["0"],end)==("CHECKED-EMPTY",1)
assert monotone_rup([[1,2],[-1]],["0"],end)==("NOT-RUP",1)
expected={0x7f40:"b40923855000c3b4ea2ed721b94a8682217e0713d9eaea8e0decd17c433fad22",
          0x7f80:"be05bde383a95e2841028cfc7a5623ea5ceecb2bc40717d96fb5c908e8a4a0aa"}
done=[]
for w in expected:
    if monotonic()>end-6: break
    cl,top,E,gaps=build(w)
    ch=sha256(f"p cnf {top} {len(cl)}\n".encode())
    for c in cl: ch.update((" ".join(map(str,c))+" 0\n").encode())
    assert ch.hexdigest()==expected[w]
    with Solver(name="g4",bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.2,min(40,end-monotonic()-3)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print(f"word {w:04x}",{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            cert(E,gaps,s.get_model()); break
        if ans is None: continue
        proof=s.get_proof()
    ph=sha256()
    for line in proof: ph.update((line+"\n").encode())
    ts=monotonic()
    result=monotone_rup(cl,proof,min(end,ts+133) if w==0x7f40 else end)
    print("monotone audit",result,"seconds",round(monotonic()-ts,2),
          "CNF",ch.hexdigest(),"proof",ph.hexdigest(),flush=True)
    if result[0]=="CHECKED-EMPTY": done.append(w)
    del proof
print("Degree 15 checked word coverage:",137+len(done),"of 139; still unchecked:",
      [f"{w:04x}" for w in expected if w not in done],flush=True)
```
