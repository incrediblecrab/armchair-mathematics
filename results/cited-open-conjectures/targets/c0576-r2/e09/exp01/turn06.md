```python
# Rebuild a resumable exact branch search. Only integer propagation and
# integer bounds on the restricted Euler polynomial can close a node.
import base64,zlib
src=r'''
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from math import comb
import os, time, subprocess, tempfile
from pathlib import Path
E=255
def sub(f,g):return f&g==f
def mask(s):return sum(1<<(int(i)-1) for i in s)
def name(f):return ''.join(str(i+1) for i in range(8) if f>>i&1)
lines={mask([i,j,i^j]) for i,j in combinations(range(1,8),2)}
rk=[f.bit_count()-3+min((E^f).bit_count(),2 if E^f in lines else 3) for f in range(256)]
cl=[sum(1<<i for i in range(8) if rk[f|1<<i]==rk[f]) for f in range(256)]
fl=[f for f in range(256) if cl[f]==f]
L,R,H=([f for f in fl if rk[f]==k] for k in (2,3,4))
V=L+R+H+[E]
def perm(u,v,w):
    img=(u,v,u^v,w,u^w,v^w,u^v^w,8)
    return tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256))
aut=[perm(u,v,w) for u,v,w in permutations(range(1,8),3) if u^v!=w]
@lru_cache(None)
def anchors(rs):
    out=[]
    for f in fl:
        xs=tuple(f&r for r in rs); js=[cl[f|r] for r in rs]
        if max(rk[x] for x in xs)<=2 and all(u&v==f for u,v in combinations(js,2)):out.append((f,xs))
    return out
def cases():
    seen=set()
    for rs in combinations(R,3):
        if rs in seen or any(cl[u|v]!=E for u,v in combinations(rs,2)):continue
        seen.update(tuple(sorted(g[r] for r in rs)) for g in aut)
        if not all(rk[x]==2 for _,xs in anchors(rs) for x in xs):continue
        stab=[g for g in aut if {g[r] for r in rs}==set(rs)]
        for hs in [(3,3,3)]+sorted(set(permutations((3,3,4)))):
            if hs!=min(tuple(hs[rs.index(g[r])] for r in rs) for g in stab):continue
            s=[g for g in stab if all(hs[i]==hs[rs.index(g[r])] for i,r in enumerate(rs))]
            for t in H:
                if t==min(g[t] for g in s):yield rs,hs,t
def bounds(case):
    rs,hs,t=case;l=[0]*256;u=[0]*256
    for f in V:u[f]=6
    l[E]=u[E]=8;l[t]=6
    for r,h in zip(rs,hs):l[r]=u[r]=h
    for _,xs in anchors(rs):
        for x in xs:l[x]=sum(hs)-8
    return l,u
@lru_cache(None)
def mid(p,b):return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
def allrows(cs):
    rows=set()
    def add(terms,b=0):
        c=Counter()
        for f,v in terms:
            if rk[f]>=2:c[f]+=v
        rows.add((tuple(sorted((f,v) for f,v in c.items() if v)),b))
    for p in fl:
        for b in fl:
            if p==b or not sub(p,b):continue
            add([(b,1),(p,-1)])
            m=[f for f in mid(p,b) if rk[f]>=2]
            def extend(i,used,sel,u):
                for j in range(i,len(m)):
                    f=m[j];delta=f^p
                    if used&delta:continue
                    s=sel+(f,);v=u|f
                    if len(s)>=2 and cl[v]==b:add([(b,1),(p,len(s)-1)]+[(g,-1) for g in s])
                    extend(j+1,used|delta,s,v)
            extend(0,0,(),p)
    for rs in {c[0] for c in cs}:
        for f,xs in anchors(rs):
            add([(E,1),(f,-1)]+[(r,-1) for r in rs]+[(x,1) for x in xs])
    # Compute each null-curve row from the Chow relations, not a
    # tight-block heuristic. Expand the orbit only after multiplication.
    @lru_cache(None)
    def step(flag):
        out=[];ch=(0,)+flag+(E,)
        for i,(p,b) in enumerate(zip(ch,ch[1:])):
            bit=(b^p)&-(b^p)
            for f in mid(p,b):out.append((flag[:i]+(f,)+flag[i:],b if f&bit else p,f))
        return out
    seen=set();cuts=set()
    for ls in combinations(L,3):
        if ls in seen:continue
        seen.update(tuple(sorted(g[l] for l in ls)) for g in aut)
        c={():1}
        for l in ls:
            d=Counter()
            for flag,m in c.items():
                for nf,p,f in step(flag):d[nf]+=m*(int(sub(l,p))-int(sub(l,f)))
            c={k:v for k,v in d.items() if v}
        d=Counter()
        for flag,m in c.items():
            for _,p,f in step(flag):d[p]+=m;d[f]-=m
        c={f:d[f] for f in V if d[f]}
        if c:
            assert c[E]==1
            cuts.update(tuple(sorted((g[f],v) for f,v in c.items())) for g in aut)
    assert len(cuts)==952
    rows.update((c,1) for c in cuts)
    return sorted(rows)

# One sparse polynomial in threshold bits of heights. In a triangle
# term tri(c+sum(w_i*z_i)), cross coefficients are w_i*w_j.
def polynomial():
    Q=Counter()
    def add(ts,v):
        if v:
            a=0
            for t in sorted(ts):a=(a<<11)+t
            Q[a]+=v
    bit=lambda f,i:8*f+i
    tri=lambda x:x*(x-1)//2
    def triexpand(pre,c,ws,v):
        add([pre],v*tri(c))
        for j,(f,w) in enumerate(ws):
            for i in range(1,7):
                b=bit(f,i);add([pre,b],v*(w*c+w*w*(i-1)+tri(w)))
                for g,t in ws[:j]:
                    for k in range(1,7):add([pre,b,bit(g,k)],v*w*t)
    add([],35)
    for t in H:
        for i in range(4,7):add([bit(t,i)],-comb(i-1,3))
    for r in R:
        s=[h for h in H if sub(r,h)]
        for i in range(3,7):
            pre=bit(r,i);v=comb(i-1,2)
            add([pre],v*(-7+i*(1-len(s))))
            for t in s:
                for k in range(1,7):add([pre,bit(t,k)],v)
    for f in L:
        rr=[r for r in R if sub(f,r)]
        for i in range(2,7):
            pre=bit(f,i);v=1-i
            triexpand(pre,-6+i*(1-len(rr)),[(r,1) for r in rr],v)
            for t in H:
                if sub(f,t):
                    s=[r for r in rr if sub(r,t)]
                    triexpand(pre,i*(len(s)-1),[(t,1)]+[(r,-1) for r in s],-v)
    return {k:v for k,v in Q.items() if v}
cpp=r"""
#include <bits/stdc++.h>
using namespace std;
using K=uint64_t;
struct Box {int l[256]={},u[256]={};};
struct Row {vector<pair<int,int>> c;int b;};
using Poly=vector<pair<K,int>>;
vector<Row> rows;vector<int> touch[256];
int lim,nodes,negative,openN;long long rootbound;bool rootok;
bool prop(Box &x,const vector<int>&fs,bool all=false){
 vector<char> in(rows.size());deque<int> q;
 auto push=[&](int j){if(!in[j]){q.push_back(j);in[j]=1;}};
 if(all)for(int j=0;j<(int)rows.size();j++)push(j);
 else for(int f:fs)for(int j:touch[f])push(j);
 while(!q.empty()){
  int j=q.front();q.pop_front();in[j]=0;auto &r=rows[j];int s=-r.b;
  for(auto [f,v]:r.c)s+=v*(v>0?x.u[f]:x.l[f]);
  if(s<0)return false;
  for(auto [f,v]:r.c){
   if(v>0){int k=x.u[f]-s/v;if(k<=x.l[f])continue;x.l[f]=k;}
   else {int k=x.l[f]+s/(-v);if(k>=x.u[f])continue;x.u[f]=k;}
   for(int a:touch[f])push(a);
  }
 }
 return true;
}
void dfs(Box &x,const Poly &P,int depth){
 if(nodes>=lim){openN++;return;}nodes++;
 unordered_map<K,int> co;
 for(auto [k,v]:P){
  K k1=0;bool ok=true;
  for(;k;k>>=11){int b=k&2047,f=b>>3,i=b%8;
   if(x.u[f]<i){ok=false;break;}if(x.l[f]<i)k1=(k1<<11)+b;
  }
  if(ok)co[k1]+=v;
 }
 int un[256][8]={};long long lb=co[0];int wt[2048]={};
 Poly red;red.reserve(co.size());
 for(auto [k,v]:co)if(v){
  red.push_back({k,v});
  if(!k)continue;
  if(k<2048)un[k>>3][k%8]+=v;
  else lb+=min(0,v);
  for(;k;k>>=11)wt[k&2047]+=abs(v);
 }
 for(int f=0;f<255;f++){int m=0,s=0;for(int i=x.l[f]+1;i<=x.u[f];i++){s+=un[f][i];m=min(m,s);}lb+=m;}
 if(!depth)rootbound=lb;
 if(lb>=0)return;
 int split=0;long long best=0;
 for(int f=0;f<255;f++)for(int i=x.l[f]+1;i<=x.u[f];i++){
  long long score=(long long)wt[8*f+i]*(1+min(i-x.l[f]-1,x.u[f]-i));
  if(score>best){best=score;split=8*f+i;}
 }
 if(!split){negative++;return;}
 int f=split>>3,i=split%8;Box y=x;y.l[f]=i;
 if(prop(y,{f}))dfs(y,red,depth+1);
 y=x;y.u[f]=i-1;if(prop(y,{f}))dfs(y,red,depth+1);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int nr,np,nc;cin>>nr>>np>>nc>>lim;rows.resize(nr);
 for(int j=0;j<nr;j++){int k;cin>>k>>rows[j].b;while(k--){int f,v;cin>>f>>v;rows[j].c.push_back({f,v});touch[f].push_back(j);}}
 Poly P(np);for(auto &[k,v]:P)cin>>k>>v;
 int base[256];for(int &v:base)cin>>v;
 Box raw;copy(base,base+256,raw.u);raw.l[255]=8;
 if(!prop(raw,{},true))return 2;
 for(int c=0;c<nc;c++){
  int id;cin>>id;Box x=raw;vector<int> fs;bool ok=true;
  for(int f=0;f<256;f++){
   int a,b;cin>>a>>b;if(a>x.l[f]||b<x.u[f])fs.push_back(f);
   x.l[f]=max(x.l[f],a);x.u[f]=min(x.u[f],b);if(x.u[f]<x.l[f])ok=false;
  }
  nodes=negative=openN=0;rootbound=999999;rootok=ok&&prop(x,fs);
  if(rootok)dfs(x,P,0);
  cout<<id<<" "<<rootok<<" "<<rootbound<<" "<<nodes<<" "<<negative<<" "<<openN<<"\n";
 }
}
"""
def run(select=lambda i,c:True,limit=120,summary=True,custom=None):
    cs=list(cases());rows=allrows(cs);Q=polynomial()
    bs=[(i,bounds(c)) for i,c in enumerate(cs) if select(i,c)] if custom is None else custom
    lines=[f'{len(rows)} {len(Q)} {len(bs)} {limit}']
    for terms,b in rows:lines.append(' '.join(map(str,[len(terms),b]+[j for t in terms for j in t])))
    lines.extend(f'{k} {v}' for k,v in Q.items())
    lines.append(' '.join(str(8 if f==E else 6 if f in V else 0) for f in range(256)))
    for i,(l,u) in bs:lines.append(str(i)+' '+' '.join(str(a) for ab in zip(l,u) for a in ab))
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'search.cpp';p.write_text(cpp);exe=Path(d)/'search'
        subprocess.run(['g++','-std=c++17','-O3',str(p),'-o',str(exe)],check=True)
        a=subprocess.run([str(exe)],input='\n'.join(lines),text=True,capture_output=True,check=True)
    ans=[tuple(map(int,s.split())) for s in a.stdout.splitlines()]
    assert len(ans)==len(bs)
    if summary:
        for typ in (9,10):
            w=[z for z in ans if sum(cs[z[0]][1])==typ]
            print('profile sum',typ,'total/packing-excluded/Q-excluded/partial/negative-box',
                  len(w),sum(not z[1] for z in w),sum(z[1] and not(z[4] or z[5]) for z in w),
                  sum(bool(z[5]) for z in w),sum(bool(z[4]) for z in w),flush=True)
            un=[z for z in w if z[4] or z[5]]
            print('unfinished IDs',[(z[0],z[2],z[4]) for z in un][:150],flush=True)
    return cs,ans
'''
# The runner reset its files between calls. Emit a transportable engine.
print('ENGINE',base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
exec(src)
start=time.monotonic()
cs,ans=run(limit=75)
print('elapsed',round(time.monotonic()-start,1),flush=True)
```
