```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
pairs = list(combinations(V, 2))
E = {p:j for j,p in enumerate(pairs,1)}
def edge(a,b):
    return E[min(a,b),max(a,b)]

L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
root = [E[L[10]], *(-E[p] for j in range(10) for p in (L[j],R[j]))]
B = set()
def row(a,ns):
    B.update(edge(a,b) for b in ns)
row(0,[11,*range(13,28)])
row(1,[6,*range(8,21),25,27])
row(2,range(13,28))
for a in (3,5): row(a,[6,*range(8,21),23,25,27])
row(4,[11,*range(14,28)])
for a in (6,8): row(a,range(16,28))
row(7,[*range(8,21),23,25,27])
row(9,range(17,28))
row(10,range(18,28))
for a in (11,13): row(a,range(21,28))
row(12,[16,*range(18,28)])
for a in (14,15): row(a,[*range(21,25),26,27])
for a in range(16,21): row(a,[21,22,24,26])
assert len(B)==214 and all((abs(x) in B)==(x>0) for x in root)

def census(blue,collect=False):
    m=[[False]*28 for _ in V]
    for (a,b),x in E.items(): m[a][b]=m[b][a]=x in blue
    F=G=C=s9=s4=0
    witnesses=[]
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9+=1
        if not m[a][i]:
            if not (m[i][b] or m[b][h] or m[h][c] or m[c][g] or
                    m[g][d] or m[d][f] or m[f][e]):
                F+=1
                if collect: witnesses.append(("F",(a,i,b,h,c,g,d,f,e)))
            if not (m[a][h] or m[h][b] or m[b][g] or m[g][c] or
                    m[c][f] or m[f][d] or m[d][e]):
                G+=1
                if collect: witnesses.append(("R",(i,a,h,b,g,c,f,d,e)))
    for a,b,c,d in combinations(V,4):
        s4+=1
        C+=m[a][b] and m[b][c] and m[c][d] and m[a][d]
    assert (s9,s4)==(6906900,20475)
    return (F,G,C),witnesses

counts,paths=census(B,True)
assert counts==(2,3,0)
# Layer the exact first-blue branch by deletions from the seed's blue
# edges incident to either end. Every red-to-blue change is free, all
# 91 middle edges are free, and the final layer has no budget at all.
charged={x for (a,b),x in E.items() if x in B and (a<7 or b>=21)}
print("branch 10 seed: census",counts,"charged blue edges",len(charged),
      "unrestricted middle edges",len(list(combinations(range(7,21),2))),flush=True)

# For each seed path edge find edge-disjoint three-edge charged chains
# which would close a monotone C4. A matching on each open circular
# arc maximizes the number: two chains there share an edge exactly
# when their first internal vertices or their last ones coincide.
@cache
def protection(a,b):
    families=[]
    for u,v in ((a,b),(b,a)):
        ws=[(u+j)%28 for j in range(1,(v-u)%28)]
        adj={w:[z for z in ws[h+1:] if edge(w,z) in charged and edge(z,v) in charged]
             for h,w in enumerate(ws) if edge(u,w) in charged}
        owner={}
        def aug(w,seen):
            for z in adj[w]:
                if z in seen: continue
                seen.add(z)
                if z not in owner or aug(owner[z],seen):
                    owner[z]=w
                    return True
            return False
        for w in adj: aug(w,set())
        families.extend((u,w,z,v) for z,w in sorted(owner.items()))
    used=[edge(x,y) for t in families for x,y in zip(t,t[1:])]
    assert len(set(used))==len(used) and set(used)<=charged
    for t in families:
        a0,b0,c0,d0=sorted(t)
        assert ({edge(x,y) for x,y in zip(t,t[1:])}|{edge(a,b)}
                =={edge(a0,b0),edge(b0,c0),edge(c0,d0),edge(d0,a0)})
    return families

packing_lb=0
for d,q in paths:
    vals=[len(protection(min(u,v),max(u,v))) for u,v in zip(q,q[1:])]
    packing_lb=max(packing_lb,min(vals))
    print("seed red path",d,q,"disjoint charged chains per edge",vals,flush=True)
print("certified minimum charged deletions from disjoint chains alone:",packing_lb,flush=True)

base=[[x] for x in root]
base.extend((-E[a,b],-E[b,c],-E[c,d],-E[a,d]) for a,b,c,d in combinations(V,4))
nv=len(E)
@cache
def path(k,l,r,d):
    global nv
    assert r-l+1>=k>=2
    nv+=1
    z=nv
    if r-l+1>k:
        s=path(k,l+1,r,1) if d else path(k,l,r-1,0)
        base.append((-s,z))
    c=[E[l,r],z]
    if k>2:
        t=path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        c.append(-t)
    base.append(c)
    return z
for a,b in pairs:
    if b-a>=8:
        base.extend(((E[a,b],-path(8,a+1,b,1)),(E[a,b],-path(8,a,b-1,0))))

# Redundant exact path clauses most relevant to the seed. The interval
# constraints above still forbid every other path in both orientations.
@cache
def possible(u,v,k,budget):
    budget-=int(edge(u,v) in B)
    if budget<0: return False
    if k==1: return True
    if abs(u-v)<k: return False
    return any(possible(v,w,k-1,budget) for w in range(min(u,v)+1,max(u,v)))
def addnear(u,v,k,budget,seq):
    if not possible(u,v,k,budget): return
    x=edge(u,v)
    seq=seq+(x,)
    if k==1:
        base.append(seq)
        return
    for w in range(min(u,v)+1,max(u,v)):
        addnear(v,w,k-1,budget-int(x in B),seq)
before=len(base)
for a,b in pairs:
    addnear(a,b,8,1,())
    addnear(b,a,8,1,())
print("exact unrestricted branch: variables",nv,"clauses",len(base),
      "including direct paths with at most one seed blue edge",len(base)-before,flush=True)

def replay(cs,f,deadline):
    f.seek(0)
    h=sha256()
    cnt=0
    with Minisat22() as v:
        ok=True
        for c in cs:
            if ok: ok=v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w=line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c=list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,cnt,"non-RUP"
            cnt+=1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,cnt,h.hexdigest()
            if cnt%4096==0 and monotonic()>deadline:
                return False,cnt,"checker timeout"
            if ok: ok=v.add_clause(c,no_return=False)

@cache
def seedstate(k,l,r,d):
    if r-l+1<k: return False
    if k==1: return True
    if d:
        return seedstate(k,l+1,r,1) or (E[l,r] not in B and seedstate(k-1,l,r-1,0))
    return seedstate(k,l,r-1,0) or (E[l,r] not in B and seedstate(k-1,l+1,r,1))

seedphase=[x if x in B else -x for x in E.values()]
def run(k,sec,deadline):
    cs=base.copy()
    # The pivot is already blue by the branch unit and costs zero.
    counted=sorted(charged-set(root))
    if k==0:
        cs.extend([x] for x in counted)
    elif k is not None:
        cs.extend(CardEnc.atmost(lits=[-x for x in counted],bound=k,top_id=nv,
                                 encoding=EncType.totalizer).clauses)
    with Glucose4(bootstrap_with=cs,with_proof=True) as g:
        g.set_phases(seedphase)
        timer=Timer(sec,g.interrupt)
        timer.start()
        try:
            ans=g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()
        if ans is True:
            pos={x for x in g.get_model() if x>0}
            blue=pos&set(E.values())
            assert all((abs(x) in blue)==(x>0) for x in root)
            assert k is None or len(charged-blue)<=k
            print("SAT: larger blue neighbors",
                  [[b for b in range(a+1,28) if E[a,b] in blue] for a in V],flush=True)
            out,_=census(blue)
            print("independent census 6906900 nine-sets, 20475 four-sets:",out,flush=True)
            assert out==(0,0,0)
            return "SAT"
        if ans is None:
            print("deletion cap",k,"unresolved; conflicts",g.accum_stats()["conflicts"],flush=True)
            return "unresolved"
        ok,cnt,h=replay(cs,g.prfile,deadline)
        print("deletion cap",k,"RUP",ok,cnt,h,"elapsed",round(monotonic()-start,1),flush=True)
        return "checked UNSAT" if ok else "unresolved"

lo=packing_lb-1
stop=None
found=False
for k in (0,2,4,6,8,12,16,24,32,48):
    if k<=lo: continue
    if monotonic()>start+180: break
    ans=run(k,min(26,start+210-monotonic()),start+222)
    if ans=="SAT":
        found=True
        break
    if ans=="checked UNSAT": lo=k
    else:
        stop=k
        break

# A timeout is not an upper bound on the number of deletions required.
if not found and stop is not None:
    for k in range(lo+1,stop):
        if monotonic()>start+195: break
        ans=run(k,min(19,start+220-monotonic()),start+235)
        if ans=="SAT":
            found=True
            break
        if ans!="checked UNSAT": break
        lo=k
print("certified lower bound on charged deletions in any branch-10 repair:",lo+1,flush=True)
if not found:
    ans=run(None,max(2,min(42,start+252-monotonic())),start+284)
    print("branch 10 without deletion limit:",ans,flush=True)
```
