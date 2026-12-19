```python
from math import comb
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import base64, zlib, struct, tempfile, subprocess, os, time
from pysat.solvers import Solver

encoded = """c-kG&K}cJ790&0CG&M#yM8<XyHri3POY#G0Sq}|N+soKtWkMAy2|JlfHV-Dm%ML3nmpU)=;H8HdIv9nyDJT>LT~+k57E>4#s;ANIvcnuJD-G=94j;b1y!Xp{|K$62GM5?UT2kr0mQ*>WL(a83%w=x6chkLbIWBL>TXIrP%91SopT~5_WlFwRN``w%NxQF{-0dnS7rM*Ib;hVr<tfL!q(d%K_Rg~JmVLLJ%(G5p%SqOA9&kvzuj(09&zP3eaz@U`ns?QbQ>M%n&aMsj)RI}2v$bTjuWqMqr*5Zir*5Zir*5Zir*5Zdr|DkPy{3Cj?{E3s^10>AE$3}HZ_9aG&fBuna?X~st=e0)x9WLo<~8%0dB?nC-m$x9-ZSr+ADbVWpU5Zjg?u49vLoM0D^$DB%k%Q0yeRYO-L8Ck%9Odn*|lX>IN%X&j(JXpTqd91W{%;Wd^$~y2D3DoXMshQSZ9-=Y(Blr6-HR5*qcwsm|(OopKh~Dn<Gy83hA3&1!pa!zw;-5aY}c0A?;_7*SWwu6uHg^j4?%pD&O%v%lya+TkLbd&phIgHcvU`AD;7)4!KMrE%6BrKIaQ=bB8$&&K3Me-pyxBGeeCAvwTUDubAg+7FgsPmRMt*4K^9f7ScBu;$4DET;>YzGs3srXPFHivd=Syd+l<SA|LWGV~jJw*4a+3kY;u89z{kN<p$$S(qM%LY_ZJ_yByNySB^O5tkYt@XK|1FY%utW<kJEF(Lkg>rJ?)Keds=PAG#0Shwel7q5IH%=st8Gx)0rl?nC#X`_O&pK6D=X4n2pCL%*Th&}-;4bQ<~#-9@@}F4A50Ip7yg_>DjKn}2z=C(_p#W||reW@$3d0*frM&L%_I&{yaybQQV^T{$BgJY=6|6np&^Cio#2`Uriv&IqI2V4O)BY_m(7BTl&2?;UJ#$^Uzmj|Tn&()lI("""
pairs=list(struct.iter_unpack('<HH',zlib.decompress(base64.b85decode(encoded))))
assert len(pairs)==369

def hist(ws,t):
    if not ws:
        if not t: yield ()
        return
    w=ws[-1]
    for i in range(t//w+1):
        for v in hist(ws[:-1],t-i*w): yield v+(i,)

def profiles(n,m):
    out=[]
    for p in hist(tuple(range(1,n+1)),n):
        rem=comb(n,2)-sum(comb(k,2)*p[k-1] for k in range(2,n+1))
        for q in hist(tuple(comb(k,2) for k in range(2,n+1)),rem):
            if sum(q)>=m: out.append(p+(0,)+q)
    return out

# Only build one-color incidence structures requested by surviving profile pairs.
# With the p-groups fixed, add off-p cliques of size >=3, largest first.
# Remaining uncovered pairs are forced two-secants.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;
using V=vector<int>;using U=uint64_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int lo(int s){return __builtin_ctz((unsigned)s);}
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
int n,pid,m;V G;
struct S{
 V L;int cl[10][10]{};int gr[10]{};U c[10]{},key=0;
 S(V v):L(move(v)){
  for(int s:G)for(int a=s;a;a&=a-1){int i=lo(a);gr[i]=s;c[i]=pc(s);
    for(int b=s;b;b&=b-1)cl[i][lo(b)]=-pc(s);}
  for(int s:L)for(int a=s;a;a&=a-1)for(int b=s;b;b&=b-1)cl[lo(a)][lo(b)]=s;
  for(int t=0;t<3;t++){U d[10]{};
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    int l=cl[i][j];int k=l>0?pc(l):l;
    d[i]+=mix(c[j]+mix(100+k));
   }
   for(int i=0;i<n;i++)c[i]=mix(c[i])+mix(d[i]);
  }
  for(int i=0;i<n;i++)key+=mix(c[i]);
 }
 bool iso(const S&o)const{
  int dom[10]{},ix[10]{},f[10]{};
  for(int i=0;i<n;i++){ix[i]=i;for(int j=0;j<n;j++)if(c[i]==o.c[j]&&pc(gr[i])==pc(o.gr[j]))dom[i]|=1<<j;if(!dom[i])return false;}
  sort(ix,ix+n,[&](int a,int b){return pc(dom[a])<pc(dom[b]);});
  auto rec=[&](auto&&self,int k,int used)->bool{
   if(k==n)return true;int x=ix[k];
   for(int a=dom[x]&~used;a;a&=a-1){int y=lo(a);bool ok=true;
    for(int j=0;j<k&&ok;j++){int u=ix[j],v=f[u],l=cl[x][u],r=o.cl[y][v];
     if(l<=0||r<=0){if(l!=r)ok=false;continue;}
     if(pc(l)!=pc(r)){ok=false;break;}
     for(int h=0;h<j;h++)if(((l>>ix[h])&1)!=((r>>f[ix[h]])&1)){ok=false;break;}
    }
    if(ok){f[x]=y;if(self(self,k+1,used|(1<<y)))return true;}
   }return false;
  };return rec(rec,0,0);
 }
};
int main(){
 while(scanf("%d%d",&n,&pid)==2){
  m=18-n;G.clear();int u=0;
  for(int k=1;k<=n;k++){int c;scanf("%d",&c);while(c--){G.push_back(((1<<k)-1)<<u);u+=k;}}
  V sizes;for(int k=1;k<=n;k++){int c;scanf("%d",&c);if(k>=3)while(c--)sizes.push_back(k);}
  reverse(sizes.begin(),sizes.end());vector<S> cur{S({})};
  for(int k:sizes){
   unordered_map<U,vector<S>> tab;
   for(auto &s:cur)for(int h=1;h<(1<<n);h++){
    if(pc(h)!=k)continue;bool ok=true;
    for(int a=h;a&&ok;a&=a-1){int i=lo(a);
     for(int b=a&(a-1);b;b&=b-1)if(s.cl[i][lo(b)]!=0){ok=false;break;}}
    if(!ok)continue;V v=s.L;v.push_back(h);S t(move(v));auto&bk=tab[t.key];bool fresh=true;
    for(auto&o:bk)if(t.iso(o)){fresh=false;break;}if(fresh)bk.push_back(move(t));
   }
   cur.clear();for(auto&kv:tab)for(auto&t:kv.second)cur.push_back(move(t));
  }
  for(auto&s:cur){bool ok=true;for(int i=0;i<n;i++){
   int d=n-pc(s.gr[i]);for(int l:s.L)if(l&(1<<i))d-=pc(l)-2;
   if(d>m-2)ok=false;}
   if(ok){sort(s.L.begin(),s.L.end());printf("%d %d",n,pid);for(int l:s.L)printf(" %d",l);puts("");}
  }
 }
}
'''

P={8:profiles(8,10),10:profiles(10,8)}
ids={8:sorted({i for i,j in pairs}),10:sorted({j for i,j in pairs})}
txt=''.join(' '.join(map(str,(n,i)+P[n][i]))+'\n' for n in ids for i in ids[n])
with tempfile.TemporaryDirectory() as d:
    src=os.path.join(d,'s.cpp');exe=os.path.join(d,'s')
    with open(src,'w') as f:f.write(cpp)
    subprocess.run(['g++','-std=c++17','-O3',src,'-o',exe],check=True)
    records=subprocess.check_output([exe],input=txt,text=True).splitlines()

def points(s):
    while s:
        b=s&-s; yield b.bit_length()-1; s-=b

def groups(n,i):
    g=[];at=0
    for k,c in enumerate(P[n][i][:n],1):
        for _ in range(c):
            g.append(((1<<k)-1)<<at);at+=k
    return tuple(g)

@lru_cache(None)
def lines(n,g,big):
    return tuple(sorted(big+tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2)
                     if not any((s>>i)&(s>>j)&1 for s in g+big)),key=lambda l:(-l.bit_count(),l)))

@lru_cache(None)
def pack(caps,ls):
    if sum(c for c,t in caps)<sum(ls) or sum(t for c,t in caps)>len(ls):return False
    if not ls:return True
    if ls[0]==2:return all(not t or c>=2 for c,t in caps) and len(ls)<=sum(c//2 for c,t in caps)
    k=ls[0]
    return any(pack(tuple(sorted(caps[:i]+caps[i+1:]+((c-k,0),))),ls[1:])
               for i,(c,t) in enumerate(caps) if c>=k and (not i or caps[i-1]!=caps[i]))

db=defaultdict(list)
for row in records:
    n,i,*L=map(int,row.split());g=groups(n,i);ls=lines(n,g,tuple(L))
    deg=tuple(sum((s>>t)&1 for s in ls) for t in range(n))
    db[n,i].append((tuple(L),ls,deg))
jobs=[]
for i,j in pairs:
    for A in db[8,i]:
        for B in db[10,j]:
            if (pack(tuple(sorted((10-d,1) for d in A[2])),tuple(l.bit_count() for l in B[1]))
                and pack(tuple(sorted((8-d,1) for d in B[2])),tuple(l.bit_count() for l in A[1]))):
                jobs.append((i,j,A,B))
print("profile-directed generator: one-color records",len(records),"joint jobs",len(jobs),flush=True)
assert len(jobs)==2800

# Exact-cover encoding: one row chooses all secants owned by a given point.
# Primary columns are points and secants. Secondary columns are R x B cells.
# Use small binary clauses or linear-size sequential AMOs.
@lru_cache(None)
def bundles(L,cap):
    out=[]
    def visit(i,used,chosen):
        if chosen:out.append((chosen,used))
        for j in range(i,len(L)):
            v=L[j]
            if not used&v and (used|v).bit_count()<=cap:
                visit(j+1,used|v,chosen+(j,))
    visit(0,0,())
    return out

def solve(A,B,limit):
    lr,lb=A[1],B[1]
    a,b=len(A[2]),len(B[2])
    prim=[[] for _ in range(a+b+len(lr)+len(lb))]
    cell=[[] for _ in range(a*b)]
    nv=0; info=[]
    for flip,(ds,ls,m) in enumerate(((A[2],lb,b),(B[2],lr,a))):
        for k,d in enumerate(ds):
            for js,used in bundles(ls,m-d):
                nv+=1;info.append((flip,k,js))
                prim[(a if flip else 0)+k].append(nv)
                for j in js:prim[a+b+(0 if flip else len(lr))+j].append(nv)
                for j in points(used):cell[j*b+k if flip else k*b+j].append(nv)
    cnf=list(prim)
    for col in prim+cell:
        if len(col)<7:
            cnf.extend([-u,-v] for u,v in combinations(col,2))
        else:
            prev=0
            for ix,u in enumerate(col):
                if prev:cnf.append([-prev,-u])
                if ix+1<len(col):
                    nv+=1;cnf.append([-u,nv])
                    if prev:cnf.append([-prev,nv])
                    prev=nv
    with Solver(name='cadical195',bootstrap_with=cnf) as s:
        s.conf_budget(limit)
        val=s.solve_limited()
        if val:
            pos={u for u in s.get_model() if u>0}
            owners=[[-1]*len(lr),[-1]*len(lb)]
            for u,(flip,k,js) in enumerate(info,1):
                if u in pos:
                    for j in js:
                        v=owners[1-flip];assert v[j]==-1;v[j]=k
            used=set()
            for f,ls in enumerate((lr,lb)):
                assert min(owners[f])>=0 and len(set(owners[f]))==(a if f else b)
                for j,l in enumerate(ls):
                    for q in points(l):
                        c=(owners[f][j],q) if f else (q,owners[f][j])
                        assert c not in used
                        used.add(c)
            return True,owners
        return val,None

# The eight forbidden triples are three lines through the image of 0,
# followed by constraints determining the image of 7. Check *induced*
# triples, not just incidence containment.
F={tuple(map(int,t)) for t in ('014','025','135','036','246','127','347','567')}
def forbidden(g,h,A,B,own):
    N=19
    L=[(s|1<<18) for s in g]+[((s<<8)|1<<18) for s in h]
    L += [s|(1<<(8+k)) for s,k in zip(A[1],own[0])]
    L += [(s<<8)|(1<<k) for s,k in zip(B[1],own[1])]
    line=[[0]*N for _ in range(N)]
    for s in L:
        for i,j in combinations(points(s),2):line[i][j]=line[j][i]=s
    def third(i,j):return line[i][j]&~((1<<i)|(1<<j))
    for x in range(N):
        trip=[(u,v) for u in range(N) if u!=x for v in points(third(x,u))]
        for i,l in trip:
            for j,m in trip:
                if line[x][i]==line[x][j]:continue
                for k,n in trip:
                    if line[x][k] in (line[x][i],line[x][j]):continue
                    if not (third(i,k)>>m&1 and third(j,l)>>n&1):continue
                    last=third(i,j)&third(k,l)&third(m,n)
                    for w in points(last):
                        f=(x,i,j,k,l,m,n,w)
                        if len(set(f))==8 and all(bool(third(f[u],f[v])>>f[t]&1)==((u,v,t) in F)
                                                   for u,v,t in combinations(range(8),3)):
                            return f
    return None

import random
random.Random(19).shuffle(jobs)
stats=Counter(); found=0;t0=time.monotonic()
for z,(i,j,A,B) in enumerate(jobs):
    if time.monotonic()-t0>195:break
    val,owners=solve(A,B,1500)
    if val:
        w=forbidden(groups(8,i),groups(10,j),A,B,owners)
        stats['SAT first cover forbidden' if w else 'SAT first cover passes 8-test']+=1
        if not w and found<2:
            print("abstract cover (not a realization): p=18, R=0..7, B=8..17;",
                  "one-color p-group masks",groups(8,i),groups(10,j),
                  "off-p (local mask, opposite local owner)",list(zip(A[1],owners[0])),
                  list(zip(B[1],owners[1])),flush=True)
            found+=1
    else:stats['UNSAT' if val is False else 'conflict budget']+=1
    if (z+1)%500==0:print("processed",z+1,stats,flush=True)
print("8,10 complete cover-feasibility results:",dict(stats),"not attempted",2800-sum(stats.values()),flush=True)
```
