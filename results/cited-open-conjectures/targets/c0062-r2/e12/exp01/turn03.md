```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb, factorial, prod
import pickle, struct, subprocess, time

start=time.monotonic()
tmp=TemporaryDirectory(prefix="mac17-")
wd=Path(tmp.name)
@cache
def parts(n,c):
    return ((),) if not n else tuple((a,)+p for a in range(min(c,n),0,-1) for p in parts(n-a,a))
P=[parts(n,n) for n in range(18)]
sh=[p for pp in P for p in reversed(pp)]
@cache
def pre(p): return tuple(accumulate(p+(0,)*(17-len(p))))
def dom(p,u): return all(x>=y for x,y in zip(pre(p),pre(u)))
@cache
def cells(p):
    return {(i,j):(v-1-j,sum(x>j for x in p[i+1:])) for i,v in enumerate(p) for j in range(v)}
@cache
def cf(p): return Counter((a,l+1) for a,l in cells(p).values())
@cache
def bf(p): return Counter((0,j) for m in Counter(p).values() for j in range(1,m+1))
def red(p,u):
    if len(p)==len(u) or any(x==y for x,y in zip(pre(p)[:len(u)-1],pre(u))): return 1
    if u[0]==1: return 2
    star=tuple(y for x in reversed(p+(0,)*(len(u)-len(p))) if (y:=p[0]-x))
    h=cf(star)-cf(p); h.pop((0,1),None)
    return 3 if sum(star)<17 and not h else 0
@cache
def hstr(p):
    out={}
    for z in product(*(range(v,p[i+1]-1 if i+1<len(p) else -1,-1) for i,v in enumerate(p))):
        v=tuple(x for x in z if x)
        cols={j for x,y in zip(p,z) for j in range(y+1,x+1)}
        hl=tuple(m for j,m in Counter(v).items() if j not in cols and j+1 in cols)
        out.setdefault(sum(p)-sum(v),[]).append((v,hl))
    return out
def add(x,y,sgn=1,j=0):
    x.extend([0]*max(0,len(y)+j-len(x)))
    for i,c in enumerate(y,j): x[i]+=sgn*c
E={():{():(1,)}}; deg={():0}; height=1
for n in range(1,18):
    par={}
    for g in P[n]:
        for a,L in hstr(g).items():
            for v,_ in L: par.setdefault((a,v),[]).append(g)
    for p in P[n]:
        row={}
        for u in P[n]:
            if not dom(p,u): continue
            a,v=u[0],u[1:]; w=[]
            for tau,hl in hstr(p).get(a,()):
                if v not in E[tau]: continue
                z=list(E[tau][v])
                for j in hl: add(z,z.copy(),-1,j)
                add(w,z)
            for g in par[a,v]:
                if g in row: add(w,row[g],-1)
            while w and not w[-1]: w.pop()
            if w: row[u]=w
        assert row[p]==[1]
        E[p]=row; deg[p]=max(map(len,row.values()))-1
        height=max(height,sum(sum(map(abs,w))*(factorial(n)//prod(a+l+1 for a,l in cells(v).values())) for v,w in row.items()))
assert height==1519899828
del E
@cache
def pred(g,r):
    lev=list(Counter(g).items()); out=[]
    for ds in product(*(range(min(m,r)+1) for j,m in lev)):
        if sum(ds)==r:
            out.append(tuple(x for (j,m),d in zip(lev,ds) for x in (j,)*(m-d)+(j-1,)*d if x))
    return out
@cache
def vp(g,v):
    rows={i for i,x in enumerate(g) if i>=len(v) or x!=v[i]}
    cols={g[i]-1 for i in rows}; z=Counter()
    for (i,j),(a,l) in cells(v).items():
        if j in cols and i not in rows:
            A,L=cells(g)[i,j]
            z[A,L+1]+=1; z[A+1,L]-=1; z[a,l+1]-=1; z[a+1,l]+=1
    return tuple((a,b,e) for (a,b),e in z.items() if e)
ops={}; idx={}; meta=[]; pairs=[]; nf=0
def op(c):
    k=tuple(sorted((a,b,e) for (a,b),e in c.items() if e))
    return ops.setdefault(k,len(ops))
def pack(*x): return struct.pack("<"+"i"*len(x),*x)
with (wd/"edges").open("wb") as f:
    for p in sh:
        n=sum(p); r=len(p); old=tuple(x-1 for x in p if x>1)
        A=sum(comb(x,2) for x in p); T=sum(i*x for i,x in enumerate(p)); sec=[]
        if n:
            for g in P[n]:
                if g==p or old not in pred(g,r): continue
                c=cf(p).copy(); c.subtract(cf(g))
                for a,b,e in vp(g,old): c[a,b]+=e
                sec.append((g,op(c)))
        for u in reversed(P[n]):
            if not dom(p,u): continue
            ix=len(meta); idx[p,u]=ix; pairs.append((p,u)); ed=[]
            if n:
                for v in pred(u,r):
                    src=idx.get((old,v))
                    if src is None: continue
                    c=cf(p).copy(); c.subtract(cf(old)); c.update(bf(v)); c.subtract(bf(u))
                    for a,b,e in vp(u,v):
                        if a==0: c[a,b]+=e
                    ed.append((src,op(c),1))
                for g,o in sec:
                    if (g,u) in idx: ed.append((idx[g,u],o,-1))
                    else: assert not dom(g,u)
            assert all(i<ix for i,_,_ in ed)
            f.write(pack(len(ed),*(x for e in ed for x in e)))
            flag=red(p,u) if n==17 else 9
            meta.append((A,T+deg[u],17-len(u),flag,*[Counter(u)[j] for j in range(1,18)])); nf+=len(ed)
with (wd/"layout").open("wb") as f:
    f.write(pack(len(meta),len(ops)))
    for row in meta: f.write(pack(*row))
    for k in ops: f.write(pack(len(k),*(x for e in k for x in e)))
print("entries,edges,MiB,setup seconds",len(meta),nf,sum(4*(a+1)*(b+1) for a,b,*_ in meta)//2**20,round(time.monotonic()-start,1),flush=True)
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using I=__int128_t; using U=uint32_t;
struct Term{int a,b,e;};
struct Entry{int A,B,m,flag,mult[17]; vector<U> c;};
int rd(FILE*f){int x;if(fread(&x,4,1,f)!=1)abort();return x;}
long long finitecnt=0,bandcnt=0,gapcnt=0,pass=0,restored=0,failures=0,col=0;
int badk,badd; I badval;
string str(I x){if(!x)return "0"; if(x<0)return "-"+str(-x);string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
inline I plusI(I x,I y){I z;if(__builtin_add_overflow(x,y,&z))throw 4;return z;}
inline I minusI(I x,I y){I z;if(__builtin_sub_overflow(x,y,&z))throw 4;return z;}
void apply(vector<U>&v,int A,int B,Term f){
 int w=B+1,a=f.a,b=f.b;if(a>A||b>B)return;
 for(int h=0;h<abs(f.e);h++){
  if(f.e>0){
   for(int i=A;i>=a;i--){U*x=&v[i*w],*y=&v[(i-a)*w];for(int j=B;j>=b;j--)x[j]-=y[j-b];}
  }else{
   for(int i=a;i<=A;i++){U*x=&v[i*w],*y=&v[(i-a)*w];for(int j=b;j<=B;j++)x[j]+=y[j-b];}
  }
 }
}
int check(const Entry&e,bool restore){
 int A=e.A,B=e.B,m=e.m,am=A,bm=B;vector<vector<I>> z(A+1,vector<I>(B+1));
 int amax=0,bmax=0;bool nz=false;
 for(int a=0;a<=A;a++)for(int b=0;b<=B;b++)if(int32_t x=e.c[a*(B+1)+b]){
  assert(abs((long long)x)<=1519899828);z[a][b]=x;nz=true;am=min(am,a);bm=min(bm,b);amax=max(a,amax);bmax=max(b,bmax);}
 if(!nz)return 0;
 for(int a=am;a<=amax;a++)z[a-am]=vector<I>(z[a].begin()+bm,z[a].begin()+bmax+1);
 A=amax-am; B=bmax-bm;z.resize(A+1);
 while(m && B){
  bool ok=true;for(auto&r:z){I s=0;for(I x:r)s=plusI(s,x);if(s){ok=false;break;}}
  if(!ok)break;
  for(auto&r:z){for(int j=1;j<=B;j++)r[j]=plusI(r[j],r[j-1]);r.pop_back();}
  B--;m--;
 }
 if(restore)for(int mult:e.mult)for(int j=2;j<=mult;j++){
  for(auto&r:z){vector<I>y(B+j);for(int i=0;i<=B;i++)for(int h=0;h<j;h++)y[i+h]=plusI(y[i+h],r[i]);r.swap(y);}
  B+=j-1;
 }
 if(!m){
  bool good=true;for(auto&r:z)for(I x:r)if(x<0)good=false;
  if(good)return 0;
 }
 int ord=max(1,m),bw=(A+1)*(B+1);
 vector<I> bands(ord*bw),gaps(ord*ord*A),v; vector<array<int,2>> ij;vector<I> val;
 for(int a=0;a<=A;a++)for(int b=0;b<=B;b++)if(z[a][b]){ij.push_back({a,b});val.push_back(z[a][b]);}
 int kmax=max(m,B+2+ord);
 for(int k=1;k<=kmax;k++){
  int L=k*A+B;v.assign(L+1,0);
  for(unsigned j=0;j<ij.size();j++){int d=k*ij[j][0]+ij[j][1];v[d]=plusI(v[d],val[j]);}
  for(int h=0;h<m;h++){
   if(L<0)break;
   I s=0;for(int d=0;d<=L;d++){s=plusI(s,v[d]);v[d]=s;}
   if(s){badk=k;return 1;} L--;
  }
  for(int d=0;d<=L;d++)if(v[d]<0){badk=k;badd=d+am*k+bm;badval=v[d];return 2;}
  if(k<=B+2)finitecnt++;
  int j=k-(B+3);
  if(j>=0 && j<ord)for(int i=0;i<=A;i++)for(int s=0;s<=B;s++){
   int d=k*i+s;bands[j*bw+i*(B+1)+s]=d<=L?v[d]:0;
  }
  int h=k-(B+1);
  if(h>=0 && h<ord)for(int u=0;u<=h;u++)for(int i=0;i<A;i++){
   int d=k*i+B+u;gaps[(u*ord+h-u)*A+i]=d<=L?v[d]:0;
  }
 }
 for(int h=1;h<ord;h++){
  for(int j=ord-1;j>=h;j--)for(int d=0;d<bw;d++){
   I &x=bands[j*bw+d];x=minusI(x,bands[(j-1)*bw+d]);}
  for(int d=0;d<bw;d++)if(bands[h*bw+d]<0)return 3;
 }
 for(int h=1;h<ord;h++)for(int u=ord-1;u>=h;u--)for(int v=0;v+u<ord;v++)for(int i=0;i<A;i++){
  int j=(u*ord+v)*A+i;gaps[j]=minusI(gaps[j],gaps[j-ord*A]);}
 for(int u=0;u<ord;u++){
  for(int h=1;h<ord-u;h++)for(int v=ord-u-1;v>=h;v--)for(int i=0;i<A;i++){
   int j=(u*ord+v)*A+i;gaps[j]=minusI(gaps[j],gaps[j-A]);}
  for(int v=0;v+u<ord;v++)for(int i=0;i<A;i++)if(gaps[(u*ord+v)*A+i]<0)return 3;
 }
 bandcnt+=bw;gapcnt+=A;return 0;
}
int main(){
 FILE*l=fopen("layout","rb"),*f=fopen("edges","rb");int N=rd(l),M=rd(l);vector<Entry> es(N);
 for(auto&e:es){e.A=rd(l);e.B=rd(l);e.m=rd(l);e.flag=rd(l);for(int&i:e.mult)i=rd(l);}
 vector<vector<Term>> ops(M);for(auto&o:ops){int k=rd(l);while(k--)o.push_back({rd(l),rd(l),rd(l)});}
 vector<U> tmp;
 for(int ix=0;ix<N;ix++){
  auto&e=es[ix];int A=e.A,B=e.B,w=B+1,sz=(A+1)*w;
  e.c.assign(sz,0);if(!ix)e.c[0]=1;
  int k=rd(f);while(k--){
   int src=rd(f),op=rd(f),sign=rd(f);auto&s=es[src];tmp.assign(sz,0);
   for(int a=0;a<=min(A,s.A);a++)memcpy(&tmp[a*w],&s.c[a*(s.B+1)],4*(min(B,s.B)+1));
   for(Term h:ops[op])apply(tmp,A,B,h);
   if(sign==1)for(int j=0;j<sz;j++)e.c[j]+=tmp[j];else for(int j=0;j<sz;j++)e.c[j]-=tmp[j];
  }
  if(e.flag==2){int sum=0;for(int a=0;a<=A;a++)for(int b=0;b<=B;b++)if(e.c[a*w+b]){assert(a==A && b==0 && e.c[a*w+b]==1);sum++;}assert(sum==1);col++;}
  if(e.flag!=0)continue;
  int rc=0;try{rc=check(e,false);}catch(int t){rc=t;}
  if(rc){int prev=rc;try{rc=check(e,true);}catch(int t){rc=t;}
    if(!rc)restored++;
    else if(failures++<12)cout<<"unresolved "<<ix<<" "<<prev<<" "<<rc<<" k,d,value "<<badk<<" "<<badd<<" "<<str(badval)<<endl;
  }
  if(!rc)pass++;
  if((pass+failures)%5000==0)cout<<"processed "<<pass+failures<<" unresolved "<<failures<<endl;
 }
 cout<<"passed restored unresolved columns finite bands gaps "<<pass<<" "<<restored<<" "<<failures<<" "<<col<<" "<<finitecnt<<" "<<bandcnt<<" "<<gapcnt<<endl;
}
'''
(wd/"s.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=wd,check=True)
p=subprocess.Popen(["./run"],cwd=wd,stdout=subprocess.PIPE,text=True)
for line in p.stdout:
    print(line.rstrip(), "pair="+str(pairs[int(line.split()[1])]) if line.startswith("unresolved") else "",flush=True)
assert p.wait()==0
print("total seconds",round(time.monotonic()-start,1))
```
