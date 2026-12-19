```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, permutations
from math import comb, gcd
from time import monotonic
import os, subprocess, tempfile
import numpy as np
import sympy as sp

# Rebuild from integer profiles, without the previous SAT filters or their
# lists of survivors. Test Pappus, then try direct coordinate contradictions.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def bits(x):
    while x:
        u=x&-x
        yield u.bit_length()-1
        x-=u

def parts(n,k):
    if not n: yield ()
    for i in range(min(n,k),0,-1):
        for v in parts(n-i,i): yield (i,)+v

@lru_cache(None)
def finite(n,k):
    if k<=2: return ((2,)*n,) if k==2 or not n else ()
    w=C(k,2)
    return tuple((k,)*j+p for j in range(n//w+1) for p in finite(n-j*w,k-1))

def halves(n,m):
    for d in parts(n,min(n-1,m-2)):
        for f in finite(C(n,2)-sum(C(k,2) for k in d),min(len(d),n-1,m-1)):
            if len(f)<m or sum(f)>n*(m-2): continue
            big=sorted((k for k in d+f if k>2),reverse=True)
            if all(sum(big[:i])-C(i,2)<=n for i in range(2,len(big)+1)):
                yield d,f

def profilepairs(a,b):
    qs=[(r,s,h) for r in range(a+1) for s in range(b+1) for h in (0,1) if r+s+h>=2]
    tot=np.array([3*C(a,r)*C(b,s) for r,s,h in qs],dtype=np.int64)
    @lru_cache(None)
    def w(i,j,e):
        return np.array([sum(C(i,u)*C(a-i,r-u)*C(j,v)*C(b-j,s-v)*
                  (3-k+(r+s+h)*(k==r+s+h))
                  for u in range(max(0,r-a+i),min(i,r)+1)
                  for v in range(max(0,s-b+j),min(j,s)+1)
                  if (k:=u+v+h*e)>=2) for r,s,h in qs],dtype=np.int64)
    z=w(1,1,0)
    def table(n,m,red):
        P=[]; A=[]
        for d,f in halves(n,m):
            def W(k,l,h): return w(k,l,h) if red else w(l,k,h)
            A.append(sum(v*W(k,0,1) for k,v in Counter(d).items())+
                     sum(v*(W(k,1,0)-k*z) for k,v in Counter(f).items()))
            P.append((d,f))
        return P,np.array(A)
    R,A=table(a,b,True); B,D=table(b,a,False)
    if not R or not B: return []
    used=np.array([sum(f) for d,f in B])
    return [(r,B[j]) for r,row in zip(R,A) for j in np.flatnonzero(
        (used+sum(r[1])<=a*b)&np.all(D>=tot-a*b*z-row,axis=1))]

@lru_cache(None)
def raw(p,m):
    d,f=p; n=sum(d); ks=tuple(k for k in f if k>2)
    states={tuple(sorted((0,)*k for k in d))}
    @lru_cache(None)
    def saved(x): return sum(ks[j]-2 for j in bits(x))
    for t,k in enumerate(ks):
        after=set(); rem=sum(v-2 for v in ks[t+1:])
        for gs in states:
            for ix in combinations(range(len(gs)),k):
                if any(i and gs[i-1]==gs[i] and i-1 not in ix for i in ix):continue
                work=list(gs)
                def choose(j,used):
                    if j==k:
                        if all(n-len(g)-saved(x)-rem<=m-2 for g in work for x in g):
                            after.add(tuple(sorted(work)))
                        return
                    i=ix[j]
                    for x in set(gs[i]):
                        if not x&used:
                            g=list(gs[i]);g[g.index(x)]|=1<<t;work[i]=tuple(sorted(g))
                            choose(j+1,used|x)
                    work[i]=gs[i]
                choose(0,0)
        states=after
        if not states:break
    ret=set()
    for groups in states:
        groups=sorted(groups,key=lambda g:(-len(g),g))
        D=[]; E=[0]*len(ks); i=0
        for g in groups:
            D.append(((1<<len(g))-1)<<i)
            for x in g:
                for j in bits(x): E[j]|=1<<i
                i+=1
        for i,j in combinations(range(n),2):
            u=(1<<i)|(1<<j)
            if not any((v&u)==u for v in D+E): E.append(u)
        cap=tuple(m-sum(v>>i&1 for v in E) for i in range(n))
        if min(cap)>=2:ret.add((tuple(D),tuple(sorted(E)),cap))
    return sorted(ret)

@lru_cache(None)
def fits(f,cap):
    @lru_cache(None)
    def rec(i,bins):
        if i==len(f):return all(hit for c,hit in bins)
        if sum(not h for c,h in bins)>len(f)-i:return False
        for j,(c,h) in enumerate(bins):
            if c>=f[i] and (not j or bins[j-1]!=(c,h)):
                g=list(bins); g[j]=(c-f[i],1)
                if rec(i+1,tuple(sorted(g))):return True
        return False
    return sum(f)<=sum(cap) and rec(0,tuple((c,0) for c in cap))

def viable(p,q):
    return any(fits(q[1],cap) for cap in {tuple(sorted(c)) for _,_,c in raw(p,sum(q[0]))})

@lru_cache(None)
def actions(D):
    n=sum(v.bit_count() for v in D); ret=[]
    def visit(i,used,p):
        if i==len(D):
            g=[0]*(1<<n)
            for m in range(1,len(g)):
                t=m&-m; g[m]=g[m-t]|(1<<p[t.bit_length()-1])
            ret.append((p,g));return
        for j,v in enumerate(D):
            if not used>>j&1 and v.bit_count()==D[i].bit_count():
                for perm in permutations(bits(v)):visit(i+1,used|1<<j,p+perm)
    visit(0,0,())
    return ret

@lru_cache(None)
def skeletons(p,m):
    seen=set();res=[]
    for D,E,cap in raw(p,m):
        big=tuple(v for v in E if v.bit_count()>2)
        if big in seen:continue
        G=[]
        E=tuple(sorted(E,key=lambda v:(-v.bit_count(),v)))
        for perm,g in actions(D):
            q=tuple(sorted(g[v] for v in big));seen.add(q)
            if q==big:G.append((perm,tuple(E.index(g[v]) for v in E)))
        res.append((len(cap),D,E,G))
    return res

src=r'''
#include <bits/stdc++.h>
using namespace std;
using P=vector<int>;
int pc(int u){return __builtin_popcount(u);}int lb(int u){return __builtin_ctz(u);}
struct Aut{P l,e;};
struct S{int n;P d,e,w,cap,occ,hits;vector<Aut> g;} A[2];
set<string> seen;long long leaves;
void load(S &s){
 int d,e,g;cin>>s.n>>d>>e>>g;
 s.d.resize(d);s.e.resize(e);for(int &u:s.d)cin>>u;for(int &u:s.e)cin>>u;
 s.w.assign(e,-1);s.occ.assign(s.n,0);s.hits.assign(s.n,0);s.g.clear();
 while(g--){Aut a;a.l.resize(s.n);a.e.resize(e);for(int &u:a.l)cin>>u;
 for(int &u:a.e)cin>>u;s.g.push_back(a);}
}
bool pappus(const P& v,int L[][24]){
 vector<vector<array<int,3>>> triples(v.size());
 for(size_t i=0;i<v.size();i++)
   for(int a=v[i];a;a&=a-1)
     for(int b=a&(a-1);b;b&=b-1)
       for(int c=b&(b-1);c;c&=c-1)
         triples[i].push_back({lb(a),lb(b),lb(c)});
 for(size_t i=0;i<v.size();i++) for(size_t j=0;j<i;j++){
   if(triples[j].empty()||triples[i].empty())continue;
   for(auto [a,b,c]:triples[i]){
     if(v[j]&((1<<a)|(1<<b)|(1<<c)))continue;
     for(auto q:triples[j]){
       if(v[i]&((1<<q[0])|(1<<q[1])|(1<<q[2])))continue;
       do{
         auto [d,e,f]=q;
         int m=L[a][e]&L[b][d],t=L[a][f]&L[c][d],u=L[b][f]&L[c][e];
         if(m&&t&&u&&m!=t&&!(L[lb(m)][lb(t)]&u))return false;
       }while(next_permutation(q.begin(),q.end()));
     }
   }
 }
 return true;
}
void check(){
 leaves++;auto &r=A[0],&b=A[1];int a=r.n,n=a+b.n+1,H=1<<(n-1);
 P v;for(int u:r.d)v.push_back(H|u);for(int u:b.d)v.push_back(H|(u<<a));
 for(int i=0;i<(int)r.e.size();i++)v.push_back(r.e[i]|(1<<(a+r.w[i])));
 for(int i=0;i<(int)b.e.size();i++)v.push_back((b.e[i]<<a)|(1<<b.w[i]));
 for(int i=0;i<a;i++)for(int j=0;j<b.n;j++)if(!(r.occ[i]>>j&1))v.push_back((1<<i)|(1<<(a+j)));
 int L[24][24]={};
 for(int u:v)for(int xx=u;xx;xx&=xx-1)
 for(int yy=xx&(xx-1);yy;yy&=yy-1){int x=lb(xx),y=lb(yy);
 assert(!L[x][y]);L[x][y]=L[y][x]=u;}
 for(int x=0;x<n;x++)for(int y=0;y<x;y++)assert(L[x][y]);
 if(!pappus(v,L))return;
 string best;
 for(auto &g:r.g)for(auto &h:b.g){
  string w(r.e.size()+b.e.size(),' ');
  for(int i=0;i<(int)r.e.size();i++)w[g.e[i]]=65+h.l[r.w[i]];
  for(int i=0;i<(int)b.e.size();i++)w[r.e.size()+h.e[i]]=65+g.l[b.w[i]];
  if(best.empty()||w<best)best=w;
 }
 if(seen.insert(best).second){cout<<"V";for(int u:v)cout<<" "<<u;cout<<"\n";}
}
void dfs(int left,const array<P,2>&G){
 if(!left){check();return;}
 int best=100,c=-1,t=-1,jmask=0;
 for(int s=0;s<2;s++){
  S &r=A[s],&b=A[1-s];int opts[32]={},supports[24]={},unused=0;
  for(int j=0;j<b.n;j++)if(!b.hits[j])unused|=1<<j;
  int rem=count(r.w.begin(),r.w.end(),-1);if(rem<pc(unused))return;
  for(int i=0;i<(int)r.e.size();i++)if(r.w[i]<0){
   int u=r.e[i];
   for(int j=0;j<b.n;j++)if(!(b.occ[j]&u)&&b.cap[j]>=pc(u)
                          &&(rem!=pc(unused)||(unused>>j&1))){
    opts[i]|=1<<j;supports[j]|=1<<i;}
   int val=pc(opts[i]);if(!val)return;
   if(val<best){best=val;c=s;t=i;jmask=opts[i];}
  }
  for(int jj=unused;jj;jj&=jj-1){int j=lb(jj);
   if(!supports[j])return;
   if(pc(supports[j])==1){best=1;c=s;t=lb(supports[j]);jmask=1<<j;}
  }
 }
 S &r=A[c],&b=A[1-c];int u=r.e[t];array<P,2> next;
 for(int g:G[c])if(r.g[g].e[t]==t)next[c].push_back(g);
 for(int jj=jmask;jj;){
  int j=lb(jj);next[1-c].clear();
  for(int g:G[1-c]){int k=b.g[g].l[j];jj&=~(1<<k);if(k==j)next[1-c].push_back(g);}
  r.w[t]=j;b.hits[j]++;b.cap[j]-=pc(u);b.occ[j]^=u;
  for(int ii=u;ii;ii&=ii-1)r.occ[lb(ii)]^=1<<j;
  dfs(left-1,next);
  for(int ii=u;ii;ii&=ii-1)r.occ[lb(ii)]^=1<<j;
  r.w[t]=-1;b.hits[j]--;b.cap[j]+=pc(u);b.occ[j]^=u;
 }
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);string name;
 while(cin>>name){load(A[0]);load(A[1]);array<P,2> G;
  for(int s=0;s<2;s++){auto &r=A[s];r.cap.assign(r.n,A[1-s].n);
   for(int u:r.e)for(int ii=u;ii;ii&=ii-1)r.cap[lb(ii)]--;
   for(int i=0;i<(int)r.g.size();i++)G[s].push_back(i);}
  seen.clear();leaves=0;dfs(A[0].e.size()+A[1].e.size(),G);
  cout<<name<<" "<<leaves<<" "<<seen.size()<<"\n";
 }}
'''

t=sp.symbols('t')
P=lambda x:sp.Poly(x,t,domain=sp.QQ)
O,I,T=map(P,(0,1,t))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def normalize(a,free):
    if not free:
        g=gcd(*a)
        return tuple(v//g for v in a) if g else None
    g=reduce(sp.Poly.gcd,a)
    if g.is_zero:return None
    a=tuple(x.exquo(g) for x in a)
    c=next(x.LC() for x in a if not x.is_zero)
    return tuple(x.mul_ground(1/c) for x in a)

def cert(V):
    n=max(V).bit_length()
    flats=tuple(v for v in V if v.bit_count()>2)
    L={(i,j):v for v in V for i in bits(v) for j in bits(v) if i!=j}
    @lru_cache(None)
    def close(M):
        ops=[]
        while True:
            active=[(v,tuple(bits(v&M))[:2]) for v in flats if v&~M and (v&M).bit_count()>=2]
            op=next(((u.bit_length()-1,*a,*b) for (x,a),(y,b) in combinations(active,2)
                     if (u:=x&y&~M)),None)
            if op is None:return M,tuple(ops)
            ops.append(op);M|=1<<op[0]
    frames=[]
    for F in combinations(range(n),4):
        M=sum(1<<i for i in F)
        if all((M&v).bit_count()<3 for v in flats):frames.append((F,*close(M)))
    for free in (0,1):
        jobs=[]
        for F,S,op in frames:
            def add(Q,ops):
                if ops:
                    excess=sum(max(0,(v&Q).bit_count()-2) for v in flats)-2*(Q.bit_count()-4)+free
                    jobs.append((-excess,-Q.bit_count(),F,ops))
            if not free:add(S,op);continue
            for k in range(n):
                if S>>k&1:continue
                v=next((v for v in flats if v>>k&1 and (v&S).bit_count()>=2),None)
                if v is not None:
                    Q,tail=close(S|1<<k)
                    add(Q,op+((k,*tuple(bits(v&S))[:2]),)+tail)
        for _,__,F,ops in sorted(jobs)[:(80 if free else 200)]:
            o,i=(O,I) if free else (0,1)
            xy=dict(zip(F,((i,o,o),(o,i,o),(o,o,i),(i,i,i))))
            eq=O; inequ=[]; reasons=[]
            for l,(k,a,b,*cd) in enumerate(ops):
                v=normalize(cross(cross(xy[a],xy[b]),cross(xy[cd[0]],xy[cd[1]])) if cd
                            else tuple(x+T*y for x,y in zip(xy[a],xy[b])),free)
                if v is None:return "zero meet",F,ops[:l+1],k
                for i,j in combinations(xy,2):
                    det=sum((x*y for x,y in zip(cross(xy[i],xy[j]),v)),o)
                    incident=bool(L[i,j]>>k&1)
                    if not free:
                        if incident!=(det==0):
                            return "constant determinant contradiction",F,ops[:l+1],(i,j,k,det,incident)
                    elif incident:
                        if not det.is_zero:
                            old=eq;eq=eq.gcd(det).monic()
                            if eq!=old:reasons.append(((i,j,k),str(det.monic().as_expr())))
                    elif det.is_zero:return "extra collinearity",F,ops[:l+1],(i,j,k)
                    else:inequ.append(det)
                if free and not eq.is_zero:
                    allow=eq.sqf_part()
                    for g in inequ:
                        if allow.degree()<=0:break
                        allow=allow.exquo(allow.gcd(g))
                    if allow.degree()<=0:return "inconsistent determinants",F,ops[:l+1],reasons
                    if not allow.count_roots(-sp.oo,sp.oo):
                        return "no real root: "+str(allow.monic().as_expr()),F,ops[:l+1],reasons
                xy[k]=v
    return None

start=monotonic()
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"enum.cpp");exe=os.path.join(tmp,"enum")
    with open(path,"w") as f:f.write(src)
    subprocess.run(["g++","-std=c++17","-O3",path,"-o",exe],check=True)
    for b in range(7,15):
        ps=profilepairs(7,b)
        good=[(r,s) for r,s in ps if viable(r,s) and viable(s,r)]
        print("b",b,"global / packed profiles",len(ps),len(good),flush=True)
        if not good:continue
        data=[];names={}
        for r,s in good:
            if b==7 and r>s:continue
            for i,R in enumerate(skeletons(r,b)):
                for j,S in enumerate(skeletons(s,7)):
                    if b==7 and r==s and i>j:continue
                    key="D"+str(len(names));names[key]=(r,s,i,j);data.append(key)
                    for n,d,e,G in (R,S):
                        data.append(" ".join(map(str,(n,len(d),len(e),len(G),*d,*e))))
                        data.extend(" ".join(map(str,(*p,*g))) for p,g in G)
        run=subprocess.run([exe],input="\n".join(data),text=True,capture_output=True,check=True)
        pending=[];stats=Counter();examples={};left=[]
        for line in run.stdout.splitlines():
            name,*tail=line.split()
            if name=="V":pending.append(tuple(map(int,tail)));continue
            leaves,ns=map(int,tail)
            assert ns==len(pending)
            stats["skeleton pairs with completions"]+=bool(leaves)
            stats["Pappus orbits"]+=ns
            for V in pending:
                c=cert(V)
                if c:
                    stats[c[0]]+=1
                    examples.setdefault(c[0],(names[name],c))
                else:left.append((name,V))
            pending=[]
        assert not pending
        print("  direct geometric tests",dict(stats),"unresolved",len(left),
              "elapsed",round(monotonic()-start,1),flush=True)
        for why,ex in examples.items():
            if why.startswith("no real"):print("  real-root obstruction",ex,flush=True)
        for name,V in left:print("  unresolved flats",name,*V,flush=True)
```
