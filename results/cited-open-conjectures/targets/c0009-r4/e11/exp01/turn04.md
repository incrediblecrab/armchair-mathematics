```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def status(a,b):
    if a==3 or b==3:
        return 1 if (b if a==3 else a)%8<3 else -1
    if a>=8>b:
        a,b=b,a
    a,b=a%8,b%8
    if a<3 and b<3:
        return -int(a>=b)
    return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))

def viable(seq):
    col=[1]*len(seq)
    for i in reversed(range(len(seq)-1)):
        row=1
        for j in range(i+1,len(seq)):
            if status(seq[i],seq[j])==-1:
                a,b=1+col[j],1+row
                if max(a,b)>=10:
                    return False
                row,col[j]=max(row,a),max(col[j],b)
    return True

def layout(w,c):
    z=27-c
    core=[int(x)+(8 if i<z else 0) for i,x in enumerate(w[c:]+'3'+w[:c])]
    slots=[[] for _ in range(29)]
    for p in range(29):
        g=(c+p)%28
        for side in range(2):
            if len(set(w[:g] if side==0 else w[g:]))!=3:
                continue
            t=4+side+(8 if p<=z else 0)
            if viable(core[:p]+[t]+core[p:]):
                slots[p].append(t)
    return core,slots

def build(w,c):
    core,slots=layout(w,c)
    n=40
    def moves(p,k):
        if p<28:
            yield core[p],(p+1,k)
        if k<12:
            for t in slots[p]:
                yield t,(p,k+1)
    layers=[{(0,0)}]
    for i in range(n):
        layers.append({v for u in layers[-1] for a,v in moves(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(n)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for a,v in moves(*u))}
    clauses=[[1]]
    nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 not in xs:
            clauses.append([x for x in xs if x!=-1])
    def flags(ks):
        ks=sorted(ks)
        if len(ks)==1:
            return {ks[0]:1}
        f={k:var() for k in ks}
        add(*f.values())
        for a,b in combinations(f.values(),2):
            add(-a,-b)
        return f
    state=[flags(q) for q in layers]
    lab=[]
    for i in range(n):
        M={u:[(a,v) for a,v in moves(*u) if v in layers[i+1]] for u in layers[i]}
        f=flags({a for m in M.values() for a,v in m})
        lab.append(f)
        for u,ts in M.items():
            st=state[i][u]
            add(-st,*(f[a] for a,v in ts))
            for a,v in ts:
                add(-st,-f[a],state[i+1][v])
        for v in layers[i+1]:
            add(-state[i+1][v],*(state[i][u] for u,ts in M.items() if any(q==v for a,q in ts)))
    E={}
    for i,j in combinations(range(n),2):
        ps=[(li,lj,status(a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}
        e=1 if ss=={1} else -1 if ss=={-1} else var()
        E[i,j]=e
        if abs(e)!=1:
            for li,lj,s in ps:
                if s:
                    add(-li,-lj,s*e)
    for i in range(n):
        for h in range(3):
            clause=[v for a,v in lab[i].items() if a%8==h]
            for j in range(n):
                if i==j: continue
                e=E[min(i,j),max(i,j)]
                if e==-1: continue
                for a,t in lab[j].items():
                    if a%8!=h: continue
                    if t==1 or e==1:
                        clause.append(e if t==1 else t)
                    else:
                        v=var()
                        add(-v,t)
                        add(-v,e)
                        clause.append(v)
            add(*clause)

    L,H={},{}
    for width in range(1,n):
        for i in range(n-width):
            j=i+width
            e=E[i,j]
            for t in range(2,min(10,width+1)+1):
                l,h=(var(),var()) if t<10 else (-1,-1)
                L[t,i,j],H[t,i,j]=l,h
                if t<10 and width>=t:
                    add(-L[t,i,j-1],l)
                    add(-H[t,i+1,j],h)
                add(e,-(1 if t==2 else H[t-1,i+1,j]),l)
                add(e,-(1 if t==2 else L[t-1,i,j-1]),h)

    two={}
    for i,j in combinations(range(n),2):
        ab=[(E[i,k],E[k,j]) for k in range(i+1,j) if E[i,k]!=-1 and E[k,j]!=-1]
        f=1 if (1,1) in ab else var() if ab else -1
        two[i,j]=f
        for a,b in ab:
            add(-a,-b,f)
    for i,k,j in combinations(range(n),3):
        add(-E[i,j],-two[i,k],-two[k,j])

    # In any blue neighborhood (read just after its anchor), four increasing
    # vertices on a blue path form C5 with the anchor. Three red levels of
    # size <=9 give the degree cap. Peeling gives the global edge lower bound.
    def atmost(xs,k,enc):
        nonlocal nv
        k-=xs.count(1)
        xs=[v for v in xs if abs(v)>1]
        if k<0:
            clauses.append([])
        elif k<len(xs):
            F=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            clauses.extend(F.clauses)
            nv=max(nv,F.nv)
    for i in range(n):
        atmost([E[min(i,j),max(i,j)] for j in range(n) if j!=i],27,EncType.seqcounter)
    atmost([-e for e in E.values()],284,EncType.cardnetwrk)
    return clauses,E,slots

def verify(m):
    def blue(i,j):
        return m[i]>>j&1
    assert len(m)==40 and all(blue(i,j)==blue(j,i) for i,j in combinations(range(40),2))
    @lru_cache(None)
    def alt(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(alt(k,j,t-1,1) for k in range(i+1,j))
        return sum(alt(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(alt(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a)
          for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

def word_rev(w):
    return ''.join(str(2-int(a)) for a in w[::-1])
words=['000100100110110111222222222','000100100111010111222222222',
       '000101000110110111222222222','000101000111010111222222222']
branches=[(w,c) for w in words for c in range(14)
          if viable(layout(w,c)[0])]
branches.sort(key=lambda q:(sum(map(len,layout(*q)[1])),q))
print("branch list",[(words.index(w),c,sum(map(len,layout(w,c)[1]))) for w,c in branches],flush=True)
start=monotonic()
tot=Counter()
for w,c in branches:
    F,E,slots=build(w,c)
    if monotonic()-start>244: break
    sec=min(25,249-(monotonic()-start))
    print("solving",w,c,[(p,[('E','L')[a%8-4] for a in ss]) for p,ss in enumerate(slots) if ss],
          "clauses",len(F),flush=True)
    with Solver(name='g4',bootstrap_with=F) as S:
        timer=Timer(sec,S.interrupt)
        timer.daemon=True
        timer.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("status",ans,"conflicts",S.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
        tot[{True:"SAT",False:"exhausted",None:"timeout"}[ans]]+=1
        if ans:
            model=set(S.get_model())
            m=[0]*40
            for (i,j),e in E.items():
                if e in model:
                    m[i]|=1<<j
                    m[j]|=1<<i
            ct=verify(m)
            print("blue neighbor masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0)
            break
print("direct branch counts",dict(tot),"each has distinct reflected branch (reverse-complement word,27-cut)")
```
