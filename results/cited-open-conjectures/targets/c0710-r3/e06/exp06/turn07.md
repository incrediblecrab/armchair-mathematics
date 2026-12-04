```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, prod, isqrt
from pathlib import Path
import tempfile, subprocess, shutil, time
import numpy as np

start=time.monotonic()
S=(0,1,11,13,20,29,30,37,45,48,51,52,56)
H=(0,1,2,5,7,12,15,22,26,35,40,51)
old=(0,1,11,13,30,45)
special=(0,3,8,35)
def norm(T): return tuple(x-T[0] for x in T)
def rev(T): return tuple(T[-1]-x for x in T[::-1])
@lru_cache(None)
def canon(V):
    g=gcd(*V); R=tuple(x//g for x in V)
    return min(R,rev(R))
def shapes(T,k): return {canon(norm(V)) for V in combinations(T,k)}
def copies(T):
    return {tuple(b+k*x for x in R) for R in (T,rev(T))
            for k in range(1,56//T[-1]+1) for b in range(57-k*T[-1])}

# Recover positive-rank quartics rather than discarding every quartic
# whose distinguished point is torsion. [24]P != 0 suffices by Mazur.
aux=(59,61,67,71,73,79)
def nontors(E,n,y,s):
    a=-sum(E); b=sum(x*z for x,z in combinations(E,2))
    for p in aux:
        if s%p==0: continue
        def add(P,Q):
            if P is None: return Q
            if Q is None: return P
            x,y=P; z,w=Q
            if x==z and (y+w)%p==0: return None
            lam=((3*x*x+2*a*x+b)*pow(2*y,-1,p) if x==z
                 else (w-y)*pow(z-x,-1,p))%p
            t=(lam*lam-a-x-z)%p
            return t,(lam*(x-t)-y)%p
        u=pow(s,-1,p)
        P=(n*u*u%p,y*u**3%p)
        R=add(P,add(P,P))
        for _ in range(3): R=add(R,R)
        if R is not None: return True
    return False

four={canon((0,)+tail) for tail in combinations(range(1,57),3)}
pos=set(); ambiguous={}
for T in four:
    L=prod(T[1:]); E=tuple(-L//x for x in T[1:])
    if nontors(E,0,L,1): pos.add(T)
    else: ambiguous[T]=E
moduli=(64,63,65,11,17,19,23,29)
sqr={m:np.array([j in {i*i%m for i in range(m)} for j in range(m)])
     for m in moduli}
def extra_point(E):
    for s in range(1,17):
        F=[s*s*e for e in E]
        if s==1: xs=np.arange(min(F),10001,dtype=np.int64)
        else:
            xs=np.unique(np.concatenate([np.arange(e-550,e+551,dtype=np.int64)
                                        for e in F+[0]]))
        for m in moduli:
            z=xs%m
            xs=xs[sqr[m][(z-F[0]%m)*(z-F[1]%m)*(z-F[2]%m)%m]]
        for x in map(int,xs):
            if gcd(x,s)!=1: continue
            v=prod(x-e for e in F)
            if v<=0: continue
            y=isqrt(v)
            if y*y==v and nontors(E,x,y,s): return True
    return False
for T,E in ambiguous.items():
    if extra_point(E): pos.add(T)
ok4=(pos|shapes(S,4)|shapes(H,4))-{canon(special)}
bad=set().union(*(copies(T) for T in four-ok4))
oldm={sum(1<<x for x in V) for V in copies(old)}
print("quartics directly proven positive",len(pos),"of reported 11754;",
      "conservative forbidden placements",len(bad),flush=True)

# Generate outer-block seeds and five-shape witnesses without relying on
# persistence. A reflected witness certifies rank/solubility of the shape,
# but is not automatically a positive parameter in the indicated orientation.
ok5=shapes(S,5); actual=set()
for q in range(1,8001):
    cs=defaultdict(list)
    for x in range(1,q+1):
        if gcd(x,q)==1: cs[x*x%q].append(x)
    for roots in cs.values():
        k=len(roots)
        for j,x0 in enumerate(roots):
            def dx(z): return roots[z%k]+z//k*q-x0
            e=dx(j+4); x=x0
            while e*(2*x+e)<=56*q:
                off=[]; z=j+1
                while True:
                    v=dx(z); n=v*(2*x+v)//q
                    if n>56: break
                    off.append(n); z+=1
                ok5.update(canon((0,)+I) for I in combinations(off,4))
                actual.update((0,)+I for I in combinations(off,5))
                x+=q
inherited={V for base in (S,H) for I in combinations(base,6)
           for V in (norm(I),rev(I))}
seeds=sorted((inherited|actual|{rev(T) for T in actual}),
             key=lambda T:(T not in inherited,T[-1],T))
seeds=[T for T in seeds if T[-1]<=49 and not any(J in bad for J in combinations(T,4))]
print("five classes witnessed or inherited",len(ok5),"six-prefix seeds",len(seeds),flush=True)

# Native exact DFS: append an index, then delete all later indices that
# would complete a forbidden four. Try priority seeds, then all prefixes.
cpp=r'''
#include <cstdio>
#include <vector>
#include <chrono>
#include <unordered_set>
using M=unsigned long long;
M bad[57][57][57]; int a[13],st=0,countout=0; long long nodes=0;
std::vector<M> old; std::unordered_set<M> done;
auto start=std::chrono::steady_clock::now();
void dfs(int n,M used,M avail,bool seeded){
 if(st)return;
 if((++nodes&262143)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>58){st=1;return;}
 if(n==6 && !seeded && done.count(used))return;
 if(n==13){for(M v:old)if((used&v)==v)return;
   printf("%llu\n",used); if(++countout==25000)st=2; return;}
 while(__builtin_popcountll(avail)>=13-n && !st){
   int k=__builtin_ctzll(avail);M b=M(1)<<k;avail^=b;M m=avail;
   for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)m&=~bad[a[i]][a[j]][k];
   a[n]=k;dfs(n+1,used|b,m,seeded);
 }
}
int main(){int nb,no,ns;scanf("%d%d%d",&nb,&no,&ns);
 for(int t=0;t<nb;t++){int i,j,k,l;scanf("%d%d%d%d",&i,&j,&k,&l);bad[i][j][k]|=M(1)<<l;}
 for(int t=0;t<no;t++){M m;scanf("%llu",&m);old.push_back(m);}
 for(int t=0;t<ns;t++){M u=0;for(int i=0;i<6;i++){scanf("%d",a+i);u|=M(1)<<a[i];}
   M m=(M(1)<<57)-(M(1)<<(1+a[5]));
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)m&=~bad[a[i]][a[j]][a[k]];
   dfs(6,u,m,true);done.insert(u);
 }
 a[0]=0;dfs(1,1,(M(1)<<57)-2,false);
 fprintf(stderr,"native nodes %lld, stop flag %d (0=complete)\n",nodes,st);
}
'''
sets=set()
cc=shutil.which("c++") or shutil.which("g++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        src=Path(td)/"four.cpp"; exe=Path(td)/"four"
        src.write_text(cpp)
        subprocess.run([cc,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
        data=["%d %d %d"%(len(bad),len(oldm),len(seeds))]
        data+=[" ".join(map(str,V)) for V in bad]+list(map(str,oldm))
        data+=[" ".join(map(str,V)) for V in seeds]
        out=subprocess.run([str(exe)],input="\n".join(data),text=True,capture_output=True,check=True)
        print(out.stderr.strip(),flush=True)
        for v in map(int,out.stdout.split()):
            sets.add(tuple(i for i in range(57) if v>>i&1))
else:
    # A smaller, explicitly bounded family on Python-only installations.
    for V in combinations(S,11):
        for j,k in combinations(set(range(57))-set(V),2):
            U=norm(tuple(sorted(V+(j,k))))
            if any(I in bad for I in combinations(U,4)): continue
            m=sum(1<<x for x in U)
            if not any(m&v==v for v in oldm): sets.add(U)
print("13-sets positively verified past the reported four cuts and old6:",len(sets),flush=True)
ps=(7,11,13,17,19,23,29,31,37,41,43)
@lru_cache(None)
def aff(T,p):
    if len({x%p for x in T})<6: return frozenset()
    sq={x*x%p for x in range(1,p)}
    return frozenset(t for t in range(p) if len({(t+i)%p in sq for i in T if (t+i)%p})<=1)
rows=[]
for U in sorted(sets):
    A=U[:6]; d=U[7]; B=norm(U[7:])
    pp=[]
    for p in ps:
        a=aff(A,p); b={(x-d)%p for x in aff(B,p)}
        if a and b and not a&b: pp.append(p)
    if pp:
        ind=(shapes(A,5)|shapes(B,5))<=ok5
        rows.append((not ind,-int(A in actual)-int(B in actual),U,tuple(pp)))
rows.sort()
print("joint affine opportunities",len(rows),"both blocks individually five-clean",
      sum(not r[0] for r in rows),flush=True)
# Use the full 5-subset audit only after inexpensive prioritization.
scored=[]
for r in rows[:1800]:
    missing=shapes(r[2],5)-ok5
    scored.append((len(missing),r))
scored.sort()
print("best (unverified five-class count, (not individually five-clean, negative number of actual blocks, U, primes)):",
      scored[:4],flush=True)

@lru_cache(None)
def fac(n):
    v=[]; j=2
    while j*j<=n:
        if not n%j:
            v.append(j)
            while not n%j: n//=j
        j+=1
    return tuple(v+([n] if n>1 else []))
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B: B[k]=v; return True
        v^=B[k]
    return False
@lru_cache(None)
def descent(T):
    L=prod(T[1:]); E=[-L//x for x in T[1:]]
    G=(-1,)+tuple(sorted({2}|{p for x,y in combinations(T,2) for p in fac(y-x)}))
    eq={}; m=len(G); witnesses=[[-e for e in E]]; extra=[]
    for e in E:
        v=[e-f for f in E]; v[E.index(e)]=prod(n for n in v if n); witnesses.append(v)
    for p in G:
        bits=1 if p<0 else 3 if p==2 else 2
        target=2 if p<0 else 6 if p==2 else 4
        sq={i*i%p for i in range(1,p)}
        @lru_cache(None)
        def sc(n):
            assert n
            if p==-1:return int(n<0)
            k=0
            while n%p==0:n//=p;k+=1
            if p==2:return (k%2)*4+((n*n-1)//8%2)*2+(n-1)//2%2
            return (k%2)*2+int(n%p not in sq)
        def hil(a,b):
            if p==-1:return a&b
            if p==2:return ((a&b)^((a>>2)&(b>>1))^((b>>2)&(a>>1)))&1
            return (((a>>1)*(b>>1)*((p-1)//2))^((a>>1)*b)^((b>>1)*a))&1
        tab=[sum(hil(sc(g),z)<<j for j,g in enumerate(G)) for z in range(1<<bits)]
        loc={}
        def add(vals):
            c=[sc(x) for x in vals]
            if c[0]^c[1]^c[2]^c[3]^c[4]:return False
            if ins(loc,sum(x<<(bits*j) for j,x in enumerate(c))):
                return ins(eq,sum((tab[c[i]]^tab[c[4]])<<(i*m) for i in range(4)))
            return False
        for v in witnesses:add(v)
        if p>0 and len(loc)<target:
            den=4 if p==2 else 1; F=[den*e for e in E]
            def vp(n):
                k=0
                while not n%p:n//=p;k+=1
                return k
            step=1
            for _ in range(1+max(vp(x-y) for x,y in combinations(F,2))+(6 if p==2 else 2)):
                for e in sorted(set(F)|{v%(step*(8 if p==2 else p)) for v in F}):
                    for j in range(1,9 if p==2 else p):
                        z=e+j*step
                        if z not in F and add([z-v for v in F]): extra.append((p,z,den))
                        if len(loc)==target:break
                    if len(loc)==target:break
                if len(loc)==target:break
                step*=p
        assert len(loc)<=target
        sc.cache_clear()
    return 4*m-len(eq)-4,G,len(eq),tuple(extra)

def trim(a):
    while a and not a[-1]:a.pop()
    return a
def qr(a,b,p):
    a=trim([x%p for x in a]); b=trim([x%p for x in b])
    q=[0]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*pow(b[-1],-1,p)%p;q[k]=c
        for i,v in enumerate(b):a[k+i]=(a[k+i]-c*v)%p
        trim(a)
    return trim(q),a
@lru_cache(None)
def disk(T,p):
    L=prod(T[1:]); y=L*L; F=[1]
    for i in T[1:]:
        F=[a*(L//i)+b for a,b in zip(F+[0],[0]+F)]
    Z=[y%p]
    for i in (1,2):
        Z.append((F[i]-sum(Z[j]*Z[i-j] for j in range(1,i)))*pow(2*y,-1,p)%p)
    u,v=[1],[]
    for n in range(1,(isqrt(p)+2)**4+1):
        vv=v+[0]*(3-len(v))
        if not u[0] and vv[0]!=Z[0]:
            assert (vv[0]+Z[0])%p==0
            u=u[1:];v=qr(v,u,p)[1]
        else:
            k=next(i for i,x in enumerate(u) if x)
            c=(Z[k]-vv[k])*pow(u[k],-1,p)%p
            l=trim([(vv[i]+c*u[i])%p for i in range(len(u))]);u=[0]+u
            if len(u)<=3:v=l
            else:
                g=F[:]
                for i,x in enumerate(l):
                    for j,z in enumerate(l):g[i+j]-=x*z
                u,rem=qr(g,u,p);assert not rem
                u=[x*pow(u[-1],-1,p)%p for x in u];v=qr([-x for x in l],u,p)[1]
        if u==[1]:break
    else:raise ArithmeticError("order")
    if n>400:return n,None,None
    m=n+2; M=p*p; da=(m+2)//2;db=(m-3)//2
    Z=[y%M];inv=pow(2*y,-1,M)
    for i in range(1,m):
        Z.append(((F[i] if i<len(F) else 0)-sum(Z[j]*Z[i-j] for j in range(1,i)))*inv%M)
    mat=np.array([[Z[i-j] if i>=j else 0 for j in range(db+1)] for i in range(da+1,m)],dtype=np.int64)
    r=0;piv=[]
    for j in range(db+1):
        nz=np.flatnonzero(mat[r:,j]%p)
        if not len(nz):continue
        k=r+int(nz[0]);mat[[r,k]]=mat[[k,r]]
        mat[r]=mat[r]*pow(int(mat[r,j]),-1,M)%M
        col=mat[:,j].copy();col[r]=0;mat=(mat-col[:,None]*mat[r])%M
        piv.append(j);r+=1
    assert r==db
    free=next(j for j in range(db+1) if j not in piv)
    b=np.zeros(db+1,dtype=np.int64);b[free]=1
    for i,j in enumerate(piv):b[j]=-mat[i,free]%M
    a=-np.convolve(b,Z)[:da+1]%M
    aa=np.convolve(a,a)%M;bb=np.convolve(np.convolve(b,b)%M,[c%M for c in F])%M
    g=np.zeros(m+3,dtype=np.int64);g[:len(aa)]+=aa;g[:len(bb)]-=bb;g%=M
    assert not g[:m].any()
    u0,u1,one=(int(z)*pow(int(g[-1]),-1,M)%M for z in g[m:])
    assert one==1 and not (u0%p or u1%p)
    c1=-Z[1]*pow(2*y*y,-1,p)%p
    return n,(u0,u1,1),((-inv*(u1//p)-c1*(u0//p))%p,(-inv*(u0//p))%p)

print("disk reference",disk(old,7),flush=True)
wins=[]; counts=Counter()
for missing,(notind,negactual,U,pp) in scored:
    if time.monotonic()-start>273:break
    A=U[:6];d=U[7];B=norm(U[7:])
    for T in (A,B):
        bound=descent(T)
        if bound[0]>1:continue
        for p in pp:
            n,u,log=disk(T,p)
            if log is None or not log[1]:continue
            counts["four+old6"]+=1
            if not notind:counts["individually five-clean"]+=1
            if not missing:counts["fully five-clean"]+=1
            row=(U,A,d,B,p,sorted(aff(A,p)),sorted((x-d)%p for x in aff(B,p)),T,
                 bound,n,u,log,missing,not notind,-negactual)
            if len(wins)<4: print("certified exclusion:",row,flush=True)
            wins.append(row)
            break
        else:continue
        break
print("distinct certified exclusions in audited rows",counts,
      "number with unresolved old five-cut overlap",sum(r[-3]>0 for r in wins),flush=True)
```
