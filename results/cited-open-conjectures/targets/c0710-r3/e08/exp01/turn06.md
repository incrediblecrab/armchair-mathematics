```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
import base64,zlib,subprocess,time

# Rebuild the input in this run. Rank over every anchored survivor, not a sample.
start=time.monotonic()
def sq(x):return x>=0 and isqrt(x)**2==x
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
def add(P,Q,u,v):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else:m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y
@lru_cache(None)
def primes(n):
    n=abs(n); p=2; r=[]
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0:n//=p
        p+=1
    return tuple(r+([n] if n>1 else []))
@lru_cache(None)
def tab(p,k):
    M=p**k
    sqr={i*i%M for i in range(M//2+1)}
    z=[(i*i%M,pow(i,4,M)) for i in range(M//2+1)]
    return M,sqr,z,z[::p]
def possible(d,A,B,p,k):
    M,S,Z,V=tab(p,k); a,b,c=d%M,A%M,(B//d)%M
    return any((a*y+b*x+c)%M in S for x,y in Z) or any((c*y+b*x+a)%M in S for x,y in V)
@lru_cache(None)
def sel(A,B):
    D=[1]
    for p in primes(B):D += [p*x for x in D]
    D += [-x for x in D]
    bad=primes(2*B*(A*A-4*B))
    return tuple(sorted(d for d in D if not (d<0 and B//d<0 and (A<=0 or A*A<4*B))
        and all(possible(d,A,B,p,k) for p in bad for k in (
                (3,5,7,9,11) if p==2 else (1,2,3) if p<=17 else (1,2)))))
@lru_cache(None)
def rk(u,v):
    best=None
    for e in (0,u,v):
        b,c=[z for z in (0,u,v) if z!=e]
        A=3*e-u-v;B=(e-b)*(e-c)
        S=sel(A,B); D=sel(-2*A,A*A-4*B)
        row=(len(S)*len(D),e,S,D)
        if best is None or row<best:best=row
        if row[0]==4:break
    return best
def fsqrt(x):
    return F(isqrt(x.numerator),isqrt(x.denominator)) if sq(x.numerator) and sq(x.denominator) else None
def tors(P,o,u,v):
    R=None; pts=set()
    for _ in range(o):
        pts.update(add(R,T,u,v) for T in (None,(0,0),(u,0),(v,0)))
        R=add(R,P,u,v)
    if len(pts)==8:
        for Q in list(pts):
            if Q is None or not Q[1]:continue
            rr=[fsqrt(Q[0]-e) for e in (0,u,v)]
            if None in rr:continue
            a,b,c=rr
            if a*b*c!=-Q[1]:c=-c
            w=a*b+b*c+c*a; H=(Q[0]+w,-Q[1]-(a+b+c)*w)
            assert add(H,H,u,v)==Q
            pts.update(add(H,T,u,v) for T in list(pts))
            break
    return pts
cuts=[]; models={}; records=[]; ids={}; infinite=set()
for i,j,k in combinations(range(1,57),3):
    s=sp(gcd(k*(j-i),j*(k-i))); s2=s*s
    u,v=k*(j-i)//s2,j*(k-i)//s2; uv=(u,v)
    P=F(j*k,s2),F(-i*j*k,s**3)
    models[i,j,k]=uv
    records.append((i,j,k,ids.setdefault(uv,len(ids))))
    if uv in infinite:continue
    R=P; o=0
    for n in range(2,9):
        R=add(R,P,u,v)
        if R is None:
            o=n;break
        if R[0].denominator!=1:break
    if not o:
        infinite.add(uv);continue
    if rk(u,v)[0]!=4:continue
    for Q in tors(P,o,u,v):
        if Q is None:t=F(0)
        elif s2*Q[0]==j*k:continue
        else:t=F(i*j*k,j*k-s2*Q[0])
        z=[x*t.denominator-t.numerator for x in (0,i,j,k)]
        if min(z)>=0 and all(sq(max(z)*w) for w in z):break
    else:cuts.append((i,j,k))
assert len(cuts)==419 and sum(57-k for i,j,k in cuts)==8612
prim=[z for z in cuts if gcd(*z)==1]
assert {tuple(d*x for x in z) for z in prim for d in range(1,56//z[-1]+1)}==set(cuts)
print("419 exact four-cuts, primitive triples (base85 of zlib-compressed unsigned bytes):",
      base64.b85encode(zlib.compress(bytes(x for z in prim for x in z),9)).decode(),flush=True)
def mask(I):return sum(1<<i for i in I)
def inds(m):return tuple(j for j in range(m.bit_length()) if m>>j&1)
# Additional named six-index exclusions from the log, no reconstruction of unnamed cuts.
old=[(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
     (0,16,17,18,25,50),(0,18,25,26,27,50),(0,1,11,13,30,45),
     (0,2,11,15,24,26)]
oldm=set()
for I in old:
    for J in [I,tuple(I[-1]-x for x in reversed(I))]:
        for d in range(1,56//J[-1]+1):
            m=mask(d*x for x in J)
            oldm.update(m<<a for a in range(57-d*J[-1]))
cpp=r'''
#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<algorithm>
#include<unordered_map>
#include<vector>
using M=uint64_t;
struct Count{int last=0,a=0,b=0,wa=0,wb=0; M ex=0;};
std::unordered_map<M,Count> freq;
M ban[57][57][57],mask; int klass[57][57][57],sel[13];
int head[30000],nxt[715],touched[715]; M four[715];
std::vector<M> old;
int total=0,after=0,wt=0,wafter=0;
void tally(){
 ++total; int weight=57-sel[12];wt+=weight;
 bool good=true;for(M x:old)if((mask&x)==x){good=false;break;}
 if(good){++after;wafter+=weight;}
 int pos=0,nt=0;
 for(int a=0;a<10;a++){int h=sel[a];M ba=M(1)<<h;
 for(int b=a+1;b<11;b++){int i=sel[b];M bb=ba|(M(1)<<i);
 for(int c=b+1;c<12;c++){int j=sel[c];M bc=bb|(M(1)<<j);
 for(int d=c+1;d<13;d++){
    int k=sel[d],g=klass[i-h][j-h][k-h];
    M f=bc|(M(1)<<k);
    int prev=head[g];
    if(prev==-1)touched[nt++]=g;
    nxt[pos]=prev;
    for(int q=prev;q!=-1;q=nxt[q]){
        M u=f|four[q];u>>=__builtin_ctzll(u);
        auto &v=freq[u];
        if(v.last!=total){v.last=total;++v.a;v.wa+=weight;
           if(good){++v.b;v.wb+=weight;if(!v.ex)v.ex=mask;}
        }
    }
    four[pos]=f;head[g]=pos++;
 }}}}
 for(int i=0;i<nt;i++)head[touched[i]]=-1;
}
inline int pop(M x){return __builtin_popcountll(x);}
void dfs(int d,M cand){
 int need=13-d,cnt=pop(cand);
 while(cnt>=need){
    M b=cand&-cand;int n=__builtin_ctzll(b);cand^=b;--cnt;
    sel[d]=n;
    if(need==1){mask^=b;tally();mask^=b;continue;}
    M c=cand;
    for(int j=1;j<d&&c;j++)for(int i=0;i<j;i++)c&=~ban[sel[i]][sel[j]][n];
    if(pop(c)>=need-1){mask^=b;dfs(d+1,c);mask^=b;}
 }
}
int main(){
 int nc,nr,no;scanf("%d%d%d",&nc,&nr,&no);
 for(int i,j,k;nc--;){scanf("%d%d%d",&i,&j,&k);for(int a=0;a+k<57;a++)ban[a][a+i][a+j]|=M(1)<<(a+k);}
 for(int i,j,k,g;nr--;){scanf("%d%d%d%d",&i,&j,&k,&g);klass[i][j][k]=g;}
 for(unsigned long long x;no--;){scanf("%llu",&x);old.push_back(x);}
 std::fill(head,head+30000,-1);sel[0]=0;mask=1;dfs(1,(M(1)<<57)-2);
 printf("TOTAL %d %d %d %d %zu\n",total,after,wt,wafter,freq.size());
 for(auto &p:freq){auto v=p.second;if(v.a>=1500 || p.first==8343)
  printf("%llu %d %d %d %d %llu\n",(unsigned long long)p.first,v.a,v.b,v.wa,v.wb,(unsigned long long)v.ex);}
}
'''
open("m.cpp","w").write(cpp)
subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","m.cpp","-o","m"],check=True)
raw=f"{len(cuts)} {len(records)} {len(oldm)}\n"+"".join("%d %d %d\n"%c for c in cuts)+ \
    "".join("%d %d %d %d\n"%r for r in records)+"".join(f"{m}\n" for m in oldm)
r=subprocess.run(["./m"],input=raw,text=True,capture_output=True,check=True)
lines=r.stdout.splitlines();print(lines[0],"(anchored, after named cuts, placements, after named cuts, union keys)")
rows=[tuple(map(int,l.split())) for l in lines[1:]]
def pairs(m):
    I=inds(m); D=defaultdict(list)
    for A in combinations(I,4):
        D[models[tuple(i-A[0] for i in A[1:])]].append(A)
    return [(uv,A,B) for uv,ls in D.items() for A,B in combinations(ls,2) if mask(set(A+B))==m]
for col in (1,2):
    print("Ranking column",col,": union : anchored support before/after, weighted before/after, certified rank-one pairs")
    count=0
    for m,a,b,wa,wb,ex in sorted(rows,key=lambda r:(-r[col],r[0])):
        verified=[(uv,A,B) for uv,A,B in pairs(m) if uv in infinite and rk(*uv)[0]==8]
        if not verified:continue
        print(inds(m),(a,b,wa,wb),verified,"example",inds(ex))
        count+=1
        if count==8:break
print("Already solved pair:",next((r for r in rows if r[0]==mask((0,1,2,4,7,13))),None))
print("Elapsed seconds:",round(time.monotonic()-start,1))
```
