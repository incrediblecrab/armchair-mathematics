```python
from pathlib import Path
import sys, time
work = Path("spread_chow_0_n858t5")
sys.path.insert(0,str(work.resolve()))
from spread import *

src = r'''
from spread import *
from collections import Counter

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def ternary_group(F,kind):
    add,mul=F.add,F.mul
    frob=lambda a,b,c:tuple(F.power(x,3) for x in (a,b,c))
    if kind=="Baer":
        base=sum(1<<i for i,v in enumerate(F.P) if max(v)<3)
        gens=F.gens()
        gens[3]=F.perm(lambda a,b,c:(mul[2][a],b,c))
        order=11232
    else:
        z=F.prim; z2=mul[z][z]
        base=sum(1<<i for i,(a,b,c) in enumerate(F.P) if mul[a][c]==mul[b][b])
        gens=[F.perm(h) for h in (lambda a,b,c:(add[add[a][mul[2][b]]][c],add[b][c],c),
                                   lambda a,b,c:(mul[z2][a],mul[z][b],c),
                                   lambda a,b,c:(c,b,a),frob)]
        order=1440
    assert base.bit_count()==(13 if kind=="Baer" else 10)
    gens=np.array(gens,np.uint8)
    ident=np.arange(91,dtype=np.uint8)
    group=[ident]
    seen={ident.tobytes()}
    for h in group:
        for v in gens[:,h]:
            key=v.tobytes()
            if key not in seen:
                seen.add(key); group.append(v.copy())
    P=np.stack(group)
    assert len(P)==order
    bp=list(bits(base))
    assert np.all(np.sort(P[:,bp],axis=1)==bp)
    join=np.full((91,91),-1,dtype=np.int16)
    anchors=[]
    for i,m in enumerate(F.lines):
        pts=list(bits(m))
        anchors.append(pts[:2])
        join[np.ix_(pts,pts)]=i
    v,w=np.array(anchors).T
    L=join[P[:,v],P[:,w]]
    return base,P,L

def constructions(F,kind):
    base,P,L=ternary_group(F,kind)
    N=len(P)
    rows=np.arange(N)
    cases={}
    seed_dist=Counter()
    for k in range(3):
        seen=set()
        for choice in it.combinations(range(91),k):
            if choice in seen: continue
            if k:
                ims=np.sort(L[:,choice],axis=1)
                orb={tuple(map(int,v)) for v in np.unique(ims,axis=0)}
                fixed=rows[np.all(ims==choice,axis=1)]
            else: orb={()}; fixed=rows
            assert len(orb)*len(fixed)==N and not seen.intersection(orb)
            seen.update(orb)
            seed_dist[k]+=1
            D=base
            for i in choice: D|=F.lines[i]
            def register(m,label,sub):
                if m in cases: return
                covered=set()
                contractions=[]
                for i in bits(m):
                    if i in covered: continue
                    orbit=set(map(int,P[sub,i]))
                    assert all((m>>j)&1 for j in orbit)
                    covered.update(orbit)
                    contractions.append(i)
                assert len(covered)==m.bit_count()
                cases[m]=(kind,choice,label,contractions)
            register(D,None,fixed)
            used=set()
            for i in range(91):
                if i in used: continue
                imgs=P[fixed,i]; op=set(map(int,imgs))
                assert not used.intersection(op)
                used.update(op)
                sub=fixed[imgs==i]
                assert len(op)*len(sub)==len(fixed)
                register(D^(1<<i),i,sub)
            assert len(used)==91
        assert len(seen)==math.comb(91,k)
    return cases,dict(seed_dist)
'''
(work/"ternary.py").write_text(src)
from ternary import *
F=Plane(3)
cases={}
for kind in ("Baer","Conic"):
    sub,hist=constructions(F,kind)
    print(kind,"seed orbits",hist,"constructions",len(sub),
          "marked reps",sum(len(v[-1]) for v in sub.values()),flush=True)
    cases.update(sub)
import pickle
with (work/"cases.pkl").open("wb") as w: pickle.dump(cases,w)
t=time.monotonic()
amb=Ambient(F)
print("ambient build seconds",round(time.monotonic()-t,3),"scalar orbit counts",
      [len(amb.size[i]) for i in range(6)],flush=True)
with (work/"ambient.pkl").open("wb") as w: pickle.dump(amb,w,protocol=5)
t=time.monotonic()
for D in list(cases)[::max(1,len(cases)//10)]:
    f,marks=amb.flags(D)
    A,B,bb,g1,g2,d=stats(f)
    print("sample",cases[D][:3],"size",D.bit_count(),"gamma",(A,g1,g2),"disc",d,flush=True)
print("sample seconds",round(time.monotonic()-t,3))
```
