```python
from itertools import combinations as C
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=monotonic()
T=10**8
seed18=0x10b6fbcd7d6eb15febc2bf3cc0bcff79fdf9c0
seed25=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0

# An AP can be shortened at EITHER end. Outer deletion removes the
# outermost blue partner of each anchor. Inner deletion removes its nearest
# blue partner on the relevant side, then compresses (i,j) to (i,j-1).
# In the latter compression every surviving edge had gap >=2. To lift
# a path, shift all of its right-side vertices one place right; the
# removed nearest partner of its final anchor then extends its final edge.
# Thus every one of the 16 peel words has EXACTLY the same vacancy count.
def build(n,k,d,edges_red,p=None):
    V=range(n); pairs=list(C(V,2)); E={e:i+1 for i,e in enumerate(pairs)}
    nv=len(E); F=[]; cache={}
    def add(*cl):
        if T not in cl: F.append([x for x in cl if x!=-T])
    def AND(x,y):
        nonlocal nv
        if -T in (x,y) or x==-y:return -T
        if x==T or x==y:return y
        if y==T:return x
        key=tuple(sorted((x,y)))
        if key not in cache:
            nv+=1; cache[key]=nv
            add(-x,-y,nv);add(x,-nv);add(y,-nv)
        return cache[key]
    def OR(x,y):return -AND(-x,-y)
    def bound(xs,b,low=False,guards=()):
        nonlocal nv
        if -T in guards:return
        pre=[-x for x in guards if x!=T]
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if low:ys,b=[-x for x in ys],len(ys)-b
        if b<0:F.append(pre)
        elif b==0:F.extend(pre+[-x] for x in ys)
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv;F.extend(pre+c for c in cc.clauses)
    def blue(i,j):return E[min(i,j),max(i,j)]
    slack=4*n-10-len(E)+edges_red
    assert slack>=0
    # Vacancy thresholds are shared down the binary tree, rather than
    # rebuilding the full 4n-10-input cardinality circuit at every leaf.
    def sweep(board,N,L,small,prior,word):
        for outer in (True,False):
            # For an inner deletion the anchor is the penultimate vertex.
            # Values True/False mean a right-side/left-side anchor.
            right=small if outer else (small==(L%2==1))
            nxt={}; vac=[]
            for h in range(1,N) if right else range(N-1):
                partners=list(range(h)) if right else list(range(N-1,h,-1))
                if not outer:partners.reverse()
                acc=-T
                for j in partners:
                    i0,j0=sorted((h,j))
                    x=board[i0,j0]
                    survive=AND(x,acc)
                    if outer:
                        shift=int(right)
                        q=(i0-shift,j0-shift)
                    else:
                        q=(i0,j0-1)
                    if 0<=q[0]<q[1]<N-1:
                        nxt[q]=survive
                    else:
                        assert survive==-T
                    acc=OR(acc,x)
                vac.append(-acc)
            assert len(nxt)==(N-1)*(N-2)//2
            # One-hot threshold outputs: prev[j] means at least j vacancies.
            counts=prior[:]
            for x in vac:
                if x==-T:continue
                counts=[T]+[OR(counts[j],AND(x,counts[j-1])) for j in range(1,slack+2)]
            add(-counts[slack+1])
            if L==3:
                for x in nxt.values():add(-x)
                add(counts[slack])
            else:
                sweep(nxt,N-1,L-1,not small if outer else small,counts,word+str(int(outer)))
    sweep(E,n,6,True,[T]+[-T]*(slack+1),"")
    # Independent exact ordered-path clauses, factored into the two
    # arms about b--e, so the peel relaxation cannot produce false SAT.
    for b in range(1,n-4):
        for e in range(b+3,n-1):
            left=right=-T
            for f in range(e+1,n):
                z=-T
                for a in range(b):z=OR(z,blue(a,f))
                left=OR(left,AND(z,blue(b,f)))
            for c in range(b+1,e-1):
                z=-T
                for h in range(c+1,e):z=OR(z,blue(c,h))
                right=OR(right,AND(z,blue(c,e)))
            add(-left,-blue(b,e),-right)
    for q in C(V,k):add(*(E[e] for e in C(q,2)))
    bmin=n-1-d
    total=n*d-2*edges_red
    assert total>=0
    extra=[];inc=[]
    for i in V:
        xs=[blue(i,j) for j in V if i!=j];inc.append(xs)
        lo=bmin+int(p is not None and i<p)
        bound(xs,lo,True)
        if p==i:bound(xs,bmin)
        if total<=5:
            with ITotalizer(lits=xs,ubound=bmin+total,top_id=nv) as tot:
                F.extend(tot.cnf.clauses);nv=tot.top_id
                extra+=tot.rhs[bmin:bmin+total]
                add(-tot.rhs[bmin+total])
    if extra:bound(extra,total)
    if p is not None:
        for i in V:
            if i==p:continue
            co=[AND(-blue(p,h),-blue(i,h)) for h in V if h not in (p,i)]
            bound(co,12,guards=[-blue(p,i)])
        for i,j in C([v for v in V if v!=p],2):
            co=[AND(AND(-blue(p,h),-blue(i,h)),-blue(j,h)) for h in V if h not in (p,i,j)]
            bound(co,5,guards=[-blue(p,i),-blue(p,j),-blue(i,j)])
    return F,nv,pairs

def checkrup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            q=line.split()
            if not q or q[0]=='d':continue
            assert q[-1]=='0'
            c=list(map(int,q[:-1]))
            assert not s.propagate(assumptions=[-x for x in c])[0],(ct,c)
            s.add_clause(c);ct+=1
        assert not s.propagate()[0]
    return ct

F,_,E=build(18,4,12,94)
with Solver(name='m22',bootstrap_with=F) as s:
    assert s.solve(assumptions=[-(z+1) if seed18>>z&1 else z+1 for z in range(len(E))])
print("all sixteen outer/inner vacancy identities checked on the N18 witness",flush=True)

# For degree 17 the first maximum is among positions 0..(425-2e).
# In the last possible position the entire preceding prefix has degree
# 16 and the entire suffix degree 17. Try those fully specified boundary
# branches as well as an unconstrained location. A None is not a proof.
work=[(17,212,1),(17,211,3),(17,210,5),(17,212,0),
      (18,210,None),(17,210,None),(18,211,None),(17,211,None)]
for d,er,p in work:
    if monotonic()-start>215:break
    F,nv,E=build(25,5,d,er,p)
    tag=(d,er,p)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        phases=[-(z+1) if seed25>>z&1 else z+1 for z in range(300)]
        s.set_phases(phases)
        s.conf_budget(155000 if p is not None else 90000)
        ans=s.solve_limited()
        print("degree ceiling,edges,first-max pivot",tag,"size",nv,len(F),
              "answer",ans,"conflicts",s.accum_stats()['conflicts'],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos=set(s.get_model())
            red={q for z,q in enumerate(E,1) if z not in pos}
            K=sum(all(e in red for e in C(q,2)) for q in C(range(25),5))
            P=sum(not any(x in red for x in ((a,f),(b,f),(b,e),(c,e),(c,h)))
                  for a,b,c,h,e,f in C(range(25),6))
            deg=[sum(i in e for e in red) for i in range(25)]
            assert K==P==0 and len(red)==er and max(deg)<=d
            assert p is None or deg.index(d)==p
            print("25 CERT",hex(sum(1<<i for i,e in enumerate(E) if e in red)),
                  len(red),K,P,deg,flush=True)
            break
        if ans is False:proof=s.get_proof()
    if ans is False:print("checked RUP additions for",tag,checkrup(F,proof),flush=True)
```
