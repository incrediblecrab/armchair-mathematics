```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# For the 21 feasible 38-projections, retain either one of the two holes.
# A 40-placement must survive BOTH 39-projections, not just one of them.
# Hole positions, ranks, actual matching edges, and all colors are searched.
clock = monotonic()
alt = (0,9,1,8,2,7,3,6,4,5)
perms = (alt,tuple(9-i for i in alt))

def card(f,p,xs,k,lower=False,guard=None):
    xs=list(xs)
    if (lower and k<=0) or (not lower and k>=len(xs)): return
    if (lower and k>len(xs)) or (not lower and k<0): cc=[[]]
    elif lower and k==len(xs): cc=[[x] for x in xs]
    elif not lower and k==0: cc=[[-x] for x in xs]
    elif not lower and k==1 and len(xs)<=14:
        cc=[[-x,-y] for x,y in combinations(xs,2)]
    else:
        fn=CardEnc.atleast if lower else CardEnc.atmost
        cc=fn(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
    if guard is None: f.extend(cc)
    else: f.extend([-guard]+row for row in cc)

def canonical(n,shift,holes):
    b=10+len(holes)
    return min((shift,holes),(n-1-((shift+b)%n),tuple(sorted(b-i for i in holes))))

def deletion(shift,holes,remove):
    gone=tuple((shift+i)%40 for i in remove)
    newshift=shift-sum(j<shift for j in gone)
    newholes=tuple(i-sum(j<i for j in remove) for i in holes if i not in remove)
    return canonical(40-len(remove),newshift,newholes)

ruled38={1:{12,13,14,15},2:{12,13,15},3:{12,13},4:{15},
         5:set(),6:set(),7:set(),8:{12,13,14,15},9:{12,13,14,15},
         10:{12,13,14,15},11:{12,13,14,15},12:{12,13,14,15},
         13:{12,13,14,15},28:{12,13,14,15},29:{15},
         30:{12,13,14,15},31:{12,13,14,15},32:{12,13,14,15}}
branches={}
for side,dist in [('X',12),('Y',28)]:
    for u in range(1,39-dist):
        v=u+dist
        for holes in combinations(range(1,12),2):
            if (u,holes)>(39-v,tuple(sorted(12-i for i in holes))): continue
            shift=u if side=='X' else v
            small,_=deletion(shift,holes,holes)
            for c in range(12,16):
                key=side,u,holes,c
                if c in ruled38[small]:
                    branches[key]=()
                else:
                    branches[key]=tuple(sorted({(*deletion(shift,holes,(h,)),c) for h in holes}))
assert len(branches)==3960 and sum(not v for v in branches.values())==2772

@lru_cache(maxsize=2)
def base(n):
    k=n-38
    p=IDPool();f=[]
    a,b=0,10+k
    V=tuple(range(n)); U=tuple(range(1,b)); H=tuple(range(b+1,n))
    E=[[0]*n for _ in V]
    for i,j in combinations(V,2): E[i][j]=E[j][i]=p.id()
    yes=p.id();f.extend(([yes],[E[a][b]]))
    hole={z:p.id() for z in U}
    sets={hs:p.id() for hs in combinations(U,k)}
    f.append(list(sets.values()))
    for hs,g in sets.items():
        f.extend([-g,hole[z] if z in hs else -hole[z]] for z in U)
    outside=[]
    for z in U:
        x,y,h=E[a][z],E[b][z],hole[z]
        f.extend(([h,x],[h,y],[-h,-x,-y]))
    for i,j in combinations(U,2): f.append([hole[i],hole[j],-E[i][j]])
    C={}
    for z in U+H:
        x,y=E[a][z],E[b][z]
        o=p.id();outside.append(o)
        f.extend(([-o,-x],[-o,-y],[o,x,y]))
        if z in H:
            g=p.id();C[z]=g
            f.extend(([-g,x],[-g,y],[g,-x,-y]))
    cg={c:p.id() for c in range(12,16)}
    f.append(list(cg.values()))
    for c,g in cg.items():
        card(f,p,C.values(),c-9,True,g);card(f,p,C.values(),c-9,False,g)
        card(f,p,outside,c-10,False,g)
    for i,j in combinations(H,2): f.append([-E[b][i],-E[a][j],-E[i][j]])

    loss=[]
    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        wr,hr=(1,3) if side==0 else (3,1)
        rank={partner:{2:yes}}
        for z in U+H:
            rr={2:p.id(),hr:p.id()}
            if z in hole: rr[wr]=-hole[z]
            rank[z]=rr
            member=E[anchor][z]
            f.append([-member]+list(rr.values()));card(f,p,rr.values(),1)
            f.extend([-x,member] for x in rr.values())
            if z in C: f.append([-C[z],rr[hr]])
        slack=[] if n==40 else [p.id()]
        loss+=slack
        card(f,p,[E[anchor][z] for z in V if z!=anchor]+slack,25,True)
        for r in (2,hr):
            col=[rank[z][r] for z in U+H]
            card(f,p,col,9-int(r==2))
            card(f,p,col+slack,7-int(r==2),True)
            targets=[(z,rank[z][r]) for z in U+H]
            if r==2: targets.append((partner,yes))
            incoming=defaultdict(list)
            for z,rz in targets:
                row=[]
                for w in U:
                    if w==z: continue
                    m=p.id();row.append(m);incoming[w].append(m)
                    f.extend(([-m,rz],[-m,-hole[w]],[-m,E[w][z]]))
                f.append([-rz]+row);card(f,p,row,1)
            for ms in incoming.values(): card(f,p,ms,1)
        order=tuple(range(anchor+1,n))+tuple(range(anchor))
        for j,z in enumerate(order):
            for r,rz in rank[z].items():
                sup=[]
                for x in order[:j]:
                    e=E[x][z]
                    for t,rx in rank[x].items():
                        if t>=r: f.append([-rz,-rx,-e])
                        if t==r-1:
                            if rx==yes: sup.append(e)
                            else:
                                d=p.id();f.extend(([-d,rx],[-d,e]));sup.append(d)
                if r>1: f.append([-rz]+sup)
    card(f,p,loss,1)

    # Work in cyclic labels for the blue test. A monotone cycle is
    # invariant under changing its starting point, unlike a red path.
    prev={(i,j):E[i][j] for i,j in combinations(V,2)}
    for t in (2,3,4):
        cur={}
        for i,j in combinations(V,2):
            if j-i<t: continue
            x=-E[i][j] if t==4 else p.id();cur[i,j]=x
            for z in range(i+t-1,j): f.append([-prev[i,z],-E[z][j],x])
        prev=cur
    for z in V: card(f,p,[E[z][j] for j in V if j!=z],27)
    return p.top,E,f,hole,sets,cg

def cut(n,shift,allowed):
    top,E,_,hole,sets,cg=base(n)
    p=IDPool(start_from=top+1);f=[]
    V=tuple(range(n)); U=tuple(hole); b=len(U)+1; H=tuple(range(b+1,n))
    lin=tuple((j-shift)%n for j in V)
    ix={z:i for i,z in enumerate(lin)}
    active=defaultdict(set)
    for hs,c in allowed: active[hs].add(c)
    for hs,g in sets.items(): f.append([-g]+[cg[c] for c in sorted(active[hs])])
    prev={}
    for t in range(2,11):
        cur={}
        for gap in range(t-1,n):
            for i in range(n-gap):
                j=i+gap
                for r in (0,1):
                    cl=[E[lin[i]][lin[j]]]
                    if t>2: cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id();cur[i,j,r]=x;cl.append(x)
                        if gap>=t:
                            sub=(i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],x])
                    f.append(cl)
        prev=cur

    # Activate a red core by its own membership, sharing each 8-core
    # between all hole choices for which it really is part of the K9.
    cores={}
    for hs,cs in active.items():
        if not cs: continue
        W=tuple(z for z in U if z not in hs)
        cores[W]=sets[hs]
        for Q in combinations(W,8):
            if Q not in cores:
                g=p.id();cores[Q]=g
                f.append([hole[z] for z in Q]+[g])
    for Q,g in cores.items():
        core=set(Q); rest=[z for z in V if z not in core]
        short=set()
        for extra in combinations(rest,10-len(Q)):
            t=sorted(Q+extra,key=ix.__getitem__)
            for perm in perms:
                edges=[(t[i],t[j]) for i,j in zip(perm,perm[1:])
                       if t[i] not in core or t[j] not in core]
                if any((i in core and j in (0,b)) or (j in core and i in (0,b))
                       or {i,j}=={0,b} for i,j in edges): continue
                short.add(tuple(sorted(E[i][j] for i,j in edges)))
        f.extend([-g]+list(cl) for cl in short)

    def pieces(seg):
        split=next((i for i in range(1,len(seg)) if ix[seg[i-1]]>ix[seg[i]]),0)
        return seg[:split],seg[split:]
    ge={}
    def ge5(a,seg):
        if (a,seg) not in ge:
            y=p.id();ge[a,seg]=y
            card(f,p,[E[a][z] for z in seg],4,guard=-y)
        return ge[a,seg]
    for j in range(5,len(H)-4):
        for L in pieces(H[:j]):
            for R in pieces(H[j:]):
                if min(len(L),len(R))>=5: f.append([-ge5(b,L),-ge5(0,R)])
    return f

def cert(rows):
    n=len(rows)
    def blue(i,j): return rows[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j): return 0
        if t==2: return 1
        if r: return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in combinations(range(n),2)) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(range(n),5)),)

def search(n,sh,allowed,seconds,deadline):
    _,E,basef,_,sets,cg=base(n)
    done={}
    with Glucose4(bootstrap_with=basef) as s:
        s.append_formula(cut(n,sh,allowed))
        def attempt(keys,asm,limit):
            if not keys or monotonic()>=deadline: return
            timer=Timer(min(limit,max(.02,deadline-monotonic())),s.interrupt)
            timer.daemon=True;timer.start()
            try: ans=s.solve_limited(assumptions=asm,expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            if ans is False:
                for hs,c in keys:
                    done[hs,c]='UNSAT'
                    s.add_clause([-sets[hs],-cg[c]])
            elif ans is True:
                positive=set(s.get_model())
                hs,=[hs for hs,g in sets.items() if g in positive]
                c,=[c for c,g in cg.items() if g in positive]
                assert (hs,c) in keys
                rows=[0]*n
                for i,j in combinations(range(n),2):
                    if E[i][j] in positive:
                        x,y=(i+sh)%n,(j+sh)%n
                        rows[x]|=1<<y;rows[y]|=1<<x
                counts=cert(rows);assert counts==(0,0,0)
                if n==40:
                    print("FULL 40-VERTEX BLUE ROW MASKS",list(map(hex,rows)),
                          "(I,R,C)",counts,"normalized shift, holes, c",sh,hs,c,flush=True)
                done[hs,c]='SAT';s.add_clause([-sets[hs],-cg[c]])
            return ans
        ans=attempt(allowed,[],seconds)
        if ans is False or (n==40 and ans is True): return done
        for c in range(12,16):
            keys={key for key in allowed if key not in done and key[1]==c}
            ans=attempt(keys,[cg[c]],seconds*.8)
            if n==40 and ans is True: return done
        for hs in sorted({hs for hs,c in allowed},key=lambda x:(min(x[0],10+len(x)-x[-1]),x)):
            keys={key for key in allowed if key not in done and key[0]==hs}
            ans=attempt(keys,[sets[hs]],seconds*.7)
            if n==40 and ans is True: return done
    return done

state39={};direct={}
def live():
    return {key:vals for key,vals in branches.items() if vals and
            not any(state39.get(v)=='UNSAT' for v in vals) and key not in direct}

for n,budget,end in [(39,1.3,112),(39,3.8,182),(40,1.8,272)]:
    remaining=live()
    if not remaining: break
    groups=defaultdict(set)
    weight=Counter()
    for (side,u,hs,c),vals in remaining.items():
        if n==39:
            for sh,hh,cc in vals:
                if (sh,hh,cc) not in state39:
                    groups[sh].add((hh,cc));weight[sh]+=1
        else:
            sh=u if side=='X' else u+28
            groups[sh].add((hs,c));weight[sh]+=1
    print('start',n,'budget',budget,'live full placements',len(remaining),
          'projected pairs to search',sum(map(len,groups.values())),flush=True)
    for sh in sorted(groups,key=lambda x:(-weight[x]/len(groups[x]),-weight[x],x)):
        if monotonic()>clock+end: break
        if n==39:
            wanted={(hh,c) for vals in live().values() for shift,hh,c in vals if shift==sh}
            allowed=groups[sh]&wanted
        else: allowed=groups[sh]
        if not allowed: continue
        done=search(n,sh,allowed,budget,min(clock+end+1,monotonic()+max(9,8*budget)))
        if n==39:
            state39.update({(sh,hh,c):v for (hh,c),v in done.items()})
        else:
            if 'SAT' in done.values(): break
            for key in remaining:
                side,u,hs,c=key
                if (u if side=='X' else u+28)==sh and done.get((hs,c))=='UNSAT':
                    direct[key]='UNSAT'
        print('n',n,'shift',sh,'tested domain',len(allowed),'resolved',dict(Counter(done.values())),
              'live',len(live()),'elapsed',round(monotonic()-clock,1),flush=True)
    if n==40: break

remaining=live()
coarse={(s,u,c) for s,u,hs,c in branches}
open_coarse={(s,u,c) for s,u,hs,c in remaining}
print('39 projection status',dict(Counter(state39.values())),
      'extra directly UNSAT 40-placements',len(direct),
      '40-placement exclusions',3960-len(remaining),'of 3960',
      'coarse exclusions',len(coarse-open_coarse),'of',len(coarse),
      'remaining coarse',sorted(open_coarse),
      'remaining placements by side,c',dict(sorted(Counter((s,c) for s,u,hs,c in remaining).items())))
```
