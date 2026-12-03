```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

def recount(n, bits):
    E = {e for e,x in zip(combinations(range(n),2), bits, strict=True) if x=="1"}
    mc = sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
             for a,b,c,d in combinations(range(n),4))
    ap = sum((a,h) not in E and (b,h) not in E and (b,g) not in E
             and (c,g) not in E and (c,f) not in E and (d,f) not in E
             and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return comb(n,2)-len(E),mc,ap

def admissible(seq,S):
    L=R=[1]*14
    for d in range(1,14):
        ll,rr=[],[]
        for i in range(14-d):
            j=i+d
            a,b=sorted((seq[i],seq[j]))
            blue=not (a in S and b not in S)
            ll.append(max(L[i],1+R[i+1] if blue else 1))
            rr.append(max(R[i+1],1+L[i] if blue else 1))
        if max(ll)>=8: return False
        L,R=ll,rr
    return True

profiles=[set() for _ in range(15)]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)): continue
    for c in range(15):
        seq=list(range(14-c,14))+list(range(14-c))
        if admissible(seq,S):
            profiles[c].add(sum(1<<j for j,t in enumerate(seq) if t in S))
assert list(map(len,profiles))==[16,9,9,8,15,9,4,7,10,10,19,24,15,17,16]

class Formula:
    def __init__(self,n,m):
        self.nv=1
        self.C=[[1]]
        self.pairs=list(combinations(range(n),2))
        self.B=B={e:self.new() for e in self.pairs}
        V=range(n)
        def b(v,w): return B[min(v,w),max(v,w)]
        H={}
        O={}
        for v,w in self.pairs:
            z=self.new()
            H[v,w],H[w,v]=z,-z
            O[v,w]=self.both(-b(v,w),z)
            O[w,v]=self.both(-b(v,w),-z)
        # H[v,w]: the clockwise open arc v..w has no red detour.
        # Choose one empty arc even for a BLUE chord. Both occupied
        # would give a red MC4 regardless of the chord's own colour.
        for a,b1,c in combinations(V,3):
            for v,w,x in ((a,b1,c),(b1,c,a),(c,a,b1)):
                self.add(-H[w,v], b(w,x), b(x,v))
        for a,b1,c,d in combinations(V,4):
            self.add(b(a,b1),b(b1,c),b(c,d),b(a,d))

        prev={(i,j):1 for i in V for j in range(i,n)}
        for s in range(2,9):
            cur={}
            for width in range(s-1,n):
                for i in range(n-width):
                    j=i+width
                    skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else
                               ((i+1,j),(i,j-1)))
                    z=-1 if s==8 else self.new()
                    cur[i,j]=z
                    self.add(-cur.get(skip,-1),z)
                    self.add(-b(i,j),-prev[tail],z)
            prev=cur

        # Exact branch totals via orientation deficits; these do not
        # depend on whether the density-only peeling bound is tight.
        delta=m-(comb(n,2)-7*n)
        D=2*delta
        mindeg=n-15
        pref={}
        exc={}
        all_ex=[]
        for v in V:
            pref[v]=self.scan([b(v,w) for w in V if w!=v],min(n-1,mindeg+D),True)
            d=pref[v][-1]
            self.add(d[mindeg])
            exc[v]=[1]+d[mindeg+1:]+[-1]
            all_ex.extend(exc[v][1:-1])
        self.exact(all_ex,D)

        for inside in (False,True):
            p=B
            misses=[]
            for t in range(6):
                q={}
                rows=(t%2==0) if inside else (t%2==1)
                for v in V:
                    line=([(v,w) for w in V if (v,w) in p] if rows else
                          [(w,v) for w in V if (w,v) in p])
                    if (rows and not inside) or (not rows and inside): line.reverse()
                    if not line: continue
                    seen=-1
                    for e in line:
                        if seen!=-1: q[e]=self.both(p[e],seen)
                        seen=-self.both(-seen,-p[e])
                    misses.append(-seen)
                p=q
            assert len(misses)==6*n-21
            for z in p.values(): self.add(-z)
            self.exact(misses,6*n-21-m)

        deficits=[[],[]]
        for v in V:
            cyc=[(v+t)%n for t in range(1,n)]
            line=[w for w in V if w!=v]
            ins=self.scan([O[w,v] for w in cyc],7,True)
            outs=self.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
            for i in range(n):
                for h in range(1,8):
                    self.add(-ins[i][h],-outs[i][8-h])
            deficits[0].extend(-x for x in ins[-1][1:])
            deficits[1].extend(-x for x in outs[0][1:])

            # A clockwise prefix of RED neighbours is completely blue
            # to a suffix of H[v,w] vertices, including blue neighbours.
            # Conversely a prefix of H[w,v] is blue to a RED suffix.
            # Split the wrapping interval at the LINEAR order boundary.
            # Four of each on separated intervals give the actual AP8.
            # Prefix/suffix threshold tables are shared across all cuts.
            blocks=[list(range(v+1,n)),list(range(v))]
            arrays=[]
            for block in blocks:
                entry={}
                for name,ls in (("r",[-b(v,w) for w in block]),
                                ("h",[H[v,w] for w in block]),
                                ("j",[H[w,v] for w in block])):
                    entry[name,"p"]=self.scan(ls,4,False)
                    entry[name,"s"]=self.scan(ls[::-1],4,False)[::-1]
                arrays.append(entry)
            for k,block in enumerate(blocks):
                a=arrays[k]
                for i in range(len(block)+1):
                    for left,right in (("r","h"),("j","r")):
                        self.add(-a[left,"p"][i][4],-a[right,"s"][i][4])
            for left,right in (("r","h"),("j","r")):
                self.add(-arrays[0][left,"p"][-1][4],
                         -arrays[1][right,"p"][-1][4])

            redp=self.scan([-b(v,w) for w in cyc],5,False)
            reds=self.scan([-b(v,w) for w in reversed(cyc)],5,False)[::-1]
            op=self.scan([O[v,w] for w in cyc],3,False)
            iss=self.scan([O[w,v] for w in reversed(cyc)],3,False)[::-1]
            def require(trigger,guard,row,base,w):
                for k in range(1,base+1):
                    for x in range(base-k+1):
                        y=base-k-x
                        self.add(-trigger,*guard,row[k],
                                 exc[v][min(x+1,len(exc[v])-1)],
                                 exc[w][min(y+1,len(exc[w])-1)])
            for i,w in enumerate(cyc):
                # If uv is blue, common red degree >=30-n-d_u-d_v;
                # without knowing uv's colour it is >=28-n-d_u-d_v.
                for side,rank in ((H[w,v],redp[i]),(H[v,w],reds[i+1])):
                    for k,g in ((28-n,()),(30-n,(-b(v,w),))):
                        if k<=5:
                            require(side,g,rank,k,w)
                # For a red chord the common red neighbours must close
                # directed triangles, hence have the opposite orientation.
                k=28-n
                if k<=3:
                    require(O[w,v],(),op[i],k,w)
                    require(O[v,w],(),iss[i+1],k,w)

            ranks=[self.new() for _ in range(14)]
            def ge(p,k): return 1 if k<=0 else (p[k] if k<len(p) else -1)
            for i,w in enumerate(line):
                p=pref[v][i]
                for h,z in enumerate(ranks):
                    k=i-h
                    if not 0<=k<len(p): continue
                    guard=(-ge(p,k),ge(p,k+1))
                    self.add(*guard,-O[v,w],z)
                    self.add(*guard,-O[w,v],-z)
            options={}
            p=pref[v][v]
            for c,words in enumerate(profiles):
                k=v-c
                if not (0<=k<=mindeg and 0<=14-c<=n-1-v): continue
                choices=[]
                for word in sorted(words):
                    if word not in options:
                        z=options[word]=self.new()
                        for h,rk in enumerate(ranks):
                            self.add(-z,rk if word>>h&1 else -rk)
                    choices.append(options[word])
                self.add(exc[v][1],-ge(p,k),ge(p,k+1),*choices)
        for ds in deficits: self.exact(ds,delta)

    def new(self):
        self.nv+=1
        return self.nv
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    def both(self,a,b):
        if -1 in (a,b): return -1
        if a==1: return b
        if b==1: return a
        z=self.new()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def scan(self,ls,k,cap):
        out=[[1]+[-1]*k]
        for x in ls:
            p=out[-1]
            if cap: self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1: z=-self.both(-a,-self.both(x,b))
                else:
                    z=self.new()
                    self.add(-a,z); self.add(-b,-x,z)
                    self.add(-z,a,b); self.add(-z,a,x)
                q.append(z)
            out.append(q)
        return out
    def exact(self,ls,k):
        if not k:
            for x in ls: self.add(-x)
        else:
            self.add(self.scan(ls,k,True)[-1][k])

def check(C,proof,deadline):
    checked=0
    with Minisat22(bootstrap_with=C) as v:
        for line in proof+["0"]:
            if line.startswith("d "): continue
            if checked%256==0 and monotonic()>deadline:
                return f"INCOMPLETE after {checked} checked additions"
            cs=list(map(int,line.split()))
            assert cs and cs.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in cs])
            if ok: return f"NON-RUP addition {checked+1}"
            checked+=1
            if not cs: return f"RUP VERIFIED: {checked} additions to contradiction"
            v.add_clause(cs)
    raise RuntimeError("no contradiction")

def run(n,m,seconds,checktime,fixed=None):
    f=Formula(n,m)
    if fixed is not None:
        for e,x in zip(f.pairs,fixed,strict=True):
            f.add(f.B[e] if x=="0" else -f.B[e])
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        t=monotonic()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("n",n,"blue",m,"vars",f.nv,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if f.B[e] in pos else "1" for e in f.pairs)
            counts=recount(n,bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
                  "over",comb(n,4),comb(n,8),"tuples",flush=True)
            assert counts==(m,0,0)
        elif ans is False:
            proof=s.get_proof() or []
            digest=sha256(("\n".join(proof)+"\n").encode()).hexdigest()
            print("blue",m,"proof lines",len(proof),"sha256",digest,
                  check(f.C,proof,monotonic()+checktime),flush=True)
        return ans

hx="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
assert run(24,121,5,0,"".join(f"{int(x,16):04b}" for x in hx)) is True
end=monotonic()+275
for i,m in enumerate((125,126,129,127,128)):
    remaining=5-i
    seconds=min(39,max(2,(end-monotonic())/remaining-6))
    chk=min(45,max(4,end-monotonic()-seconds-25*(remaining-1)))
    if run(25,m,seconds,chk) is True: break
```
