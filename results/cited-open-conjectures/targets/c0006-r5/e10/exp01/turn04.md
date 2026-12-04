```python
from itertools import combinations
from time import monotonic
from threading import Timer
from base64 import b85encode
from zlib import compress
from pysat.solvers import Solver

# A disjoint 9-path and 7-path, or two disjoint 8-paths, were excluded in turn 2.
# Thus (6,7,7,8) implies a (7,7,6) projection with GLOBAL red path cap 7.
# For (7,7,7,7), every triple has global cap 8. Mark a pair of chains
# if their union contains an 8-path. Marked pairs cannot be disjoint;
# hence there is a triple A,B,C in which AB and AC are both unmarked.
start = monotonic()
def engine(n,h):
    E = {ij:k for k,ij in enumerate(combinations(range(n),2),1)}
    s = Solver(name="g4")
    add = s.add_clause
    for a,b,c,d,e,f in combinations(range(n),6):
        add([-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[e,f],-E[a,f]])
        add([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]])
    m = len(E)
    for a,b,c in combinations(range(n),3):
        x,y,z = E[a,b],E[b,c],E[a,c]
        add([-x,-y,m+z])
        add([-m-x,-y,2*m+z])
        add([-m-x,-2*m-y,-z])
        add([z,y,3*m+y])
        add([x,z,4*m+z])
        add([-3*m-z,5*m+x])
        add([-4*m-y,6*m+z])
    for z in E.values():
        add([-5*m-z,z,-6*m-z])
    def lev(i,t):
        return 7*m+1+i*(h-1)+t-2   # height of i is at least t
    for i in range(n):
        for t in range(3,h+1):
            add([-lev(i,t),lev(i,t-1)])
    for (i,j),v in E.items():
        add([-v,lev(j,2)])
        add([-v,-lev(i,h)])
        for t in range(2,h):
            add([-v,-lev(i,t),lev(j,t+1)])
    return s,E,lev

def assumptions(chains,h,E,lev,low=()):
    ass = []
    pos = {}
    for a,ch in enumerate(chains):
        for r,i in enumerate(ch,1):
            pos[i] = a,r
            hi = h-len(ch)+r
            if r>1: ass.append(lev(i,r))
            if hi<h: ass.append(-lev(i,hi+1))
        ass.extend(E[i,j] for i,j in zip(ch,ch[1:]))
        ass.extend(-E[i,j] for i,j in zip(ch,ch[5:]))
    for (i,j),x in E.items():
        a,r=pos[i]
        b,t=pos[j]
        cap=7 if tuple(sorted((a,b))) in low else h
        if r>=cap-len(chains[b])+t:
            ass.append(-x)
    return ass

def timed(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.daemon=True
    timer.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

words={}
for p,q,h in ((7,7,7),(7,7,8),(7,6,7)):
    n=p+q
    s,E,lev=engine(n,h)
    feasible=[]
    states=[]
    previous=set(words.get((p,q,h-1),()))
    for A in combinations(range(n),p):
        if p==q and A[0]!=0:
            continue
        B=tuple(i for i in range(n) if i not in A)
        if A in previous:
            ans=True
        else:
            ans=timed(s,assumptions([A,B],h,E,lev),2) if monotonic()-start<155 else None
        states.append(2 if ans is None else int(ans))
        if ans is not False:
            feasible.append(A)
            if p==q: feasible.append(B)
    words[p,q,h]=feasible
    print("pair",p,q,"global cap",h,"SAT/UNSAT/unknown",
          *(states.count(i) for i in (1,0,2)),
          "states",b85encode(compress(bytes(states),9)).decode(),flush=True)
    s.delete()

# For fixed AB, let Acount[k], Bcount[k] be the numbers of As and Bs
# before the kth C. The three binary words specify an interleaving iff
# each (Acount[k],Bcount[k]) is a prefix-count pair of AB.
def possible(z,lowstar):
    ht=8 if lowstar else 7
    AB=words[7,7,7]
    AC=words[7,z,7]
    BC=words[7,z,ht]
    def cuts(A):
        return tuple(j-k for k,j in enumerate(i for i in range(7+z) if i not in A))
    ac=[cuts(A) for A in AC]
    bc=[cuts(B) for B in BC]
    allbits=(1<<len(bc))-1
    span={}
    for k in range(z):
        atoms=[0]*8
        for idx,t in enumerate(bc):
            atoms[t[k]] |= 1<<idx
        for i in range(8):
            b=0
            for j in range(i,8):
                b |= atoms[j]
                span[k,i,j]=b
    for A in AB:
        # In (7,7,6), A and B have identical roles.
        if not lowstar and A[0]!=0: continue
        v=tuple(0 if i in A else 1 for i in range(14))
        lows=[8]*8
        highs=[-1]*8
        a=b=0
        for j in (*v,2):
            lows[a]=min(lows[a],b)
            highs[a]=max(highs[a],b)
            if j==0: a+=1
            if j==1: b+=1
        table=[[span[k,lows[t],highs[t]] for t in range(8)] for k in range(z)]
        for t in ac:
            bits=allbits
            for k,x in enumerate(t):
                bits &= table[k][x]
                if not bits: break
            if bits:
                yield v,t,bits,bc

def triple_words(z,star):
    for v,t,bits,bc in possible(z,star):
        while bits:
            bit=bits&-bits
            bits-=bit
            u=bc[bit.bit_length()-1]
            slots=[x+y for x,y in zip(t,u)]
            w=[]
            k=0
            for j in range(15):
                while k<z and slots[k]==j:
                    w.append(2)
                    k+=1
                if j<14: w.append(v[j])
            yield tuple(w)

tasks=[]
for z,star in ((6,False),(7,True)):
    count=sum(bits.bit_count() for _,_,bits,_ in possible(z,star))
    print("triple", (7,7,z),"pair-compatible words",count,
          "(A before B for 776; fully labelled for 777)",flush=True)
    if count:
        h=8 if star else 7
        s,E,lev=engine(14+z,h)
        tasks.append([z,star,h,s,E,lev,triple_words(z,star),[0,0,0],count])

while tasks and monotonic()-start<267:
    for task in tasks[:]:
        z,star,h,s,E,lev,it,stats,count=task
        finished=False
        for _ in range(250):
            if monotonic()-start>=267: break
            w=next(it,None)
            if w is None:
                finished=True
                break
            ch=[[i for i,x in enumerate(w) if x==j] for j in range(3)]
            ass=assumptions(ch,h,E,lev,((0,1),(0,2)) if star else ())
            ans=timed(s,ass,1)
            stats[2 if ans is None else int(ans)]+=1
            if ans is True:
                red={ij for ij,x in E.items() if x in setmodel} if False else None
                model=set(s.get_model())
                red={ij for ij,x in E.items() if x in model}
                nr=nb=0
                for a,b,c,d,e,f in combinations(range(14+z),6):
                    nr+=all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                    nb+=all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                dep=[]
                for j in range(14+z):
                    dep.append(1+max((dep[i] for i in range(j) if (i,j) in red),default=0))
                assert nr==nb==0 and max(dep)<=h
                print("feasible projection",z,''.join(map(str,w)),nr,nb,"height",max(dep),
                      "red rows",[format(sum(1<<(j-i-1) for j in range(i+1,14+z)
                                             if (i,j) in red),'x') for i in range(13+z)],
                      flush=True)
                finished=True
                break
        if finished or sum(stats)==count:
            print("triple",z,"UNSAT/SAT/unknown",stats,"of",count,flush=True)
            tasks.remove(task)
            s.delete()
for z,star,h,s,E,lev,it,stats,count in tasks:
    print("triple",z,"UNSAT/SAT/unknown",stats,"of",count,flush=True)
    s.delete()
```
