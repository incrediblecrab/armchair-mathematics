```python
import itertools, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import networkx as nx

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def adj(g):
    return [sum(1<<j for j in g[i]) for i in range(len(g))]
def attach(a, xs, edges=()):
    h=len(a)
    q=a+[0]*(1+len(xs))
    for j,x in enumerate(xs,h+1):
        q[j]=x|1<<h
        q[h]|=1<<j
        for i in bits(x): q[i]|=1<<j
    for i,j in edges:
        i+=h+1; j+=h+1
        q[i]|=1<<j; q[j]|=1<<i
    return q
def path(q):
    def go(i,p,no):
        if len(p)==6: return p
        for j in bits(q[i]&~no):
            z=go(j,p+(j,),no|q[i]|1<<j)
            if z: return z
    for i in range(len(q)):
        z=go(i,(i,),1<<i)
        if z:return z
def game(q,h):
    n=len(q); full=(1<<h)-1
    N=[m|1<<i for i,m in enumerate(q)]
    P=list(itertools.combinations_with_replacement(range(n),2))
    ix={p:i for i,p in enumerate(P)}
    D=[{ix[min(k,l),max(k,l)] for k in bits(N[i]) for l in bits(N[j])} for i,j in P]
    s=[full&~(N[i]|N[j]) for i,j in P]
    while True:
        r=[]
        for m in s:
            z=m
            for i in bits(m):z|=N[i]
            r.append(z)
        t=[]
        for z,ds in zip(s,D):
            for d in ds:
                z &= r[d]
                if not z:break
            t.append(z)
        if t==s:return sum(m.bit_count() for m in s),sum(map(bool,s)),len(s)
        s=t
a=adj(nx.from_graph6_bytes(b"M@Q?wxdXdQtSsTsi?"))
h=len(a); ms=[]
for x in range(1,1<<h):
    if x.bit_count()>6:continue
    q=attach(a,[x])
    if path(q) is None:
        z=game(q,h)
        if z[1]==z[2]:ms.append(x)
print("degree-seven ambient: exact single survivors",ms,flush=True)
prev={(x,) for x in ms}
for k in range(2,8):
    nxt=set(); c=Counter(); ex=None
    for seq in itertools.combinations_with_replacement(ms,k):
        if not all(seq[:i]+seq[i+1:] in prev for i in range(k)):continue
        c["all deletions viable"]+=1
        q=attach(a,seq)
        if max(map(int.bit_count,q))>7:continue
        c["degree legal"]+=1
        z=game(q,h)
        if z[1]!=z[2]:continue
        c["guard resists with edges omitted"]+=1
        # A pair may be forced adjacent/nonadjacent irrespective of later vertices.
        ok=True
        for i,j in itertools.combinations(range(k),2):
            def possible(e):
                t=attach(a,[seq[i],seq[j]],[(0,1)] if e else [])
                return max(map(int.bit_count,t))<=7 and path(t) is None
            if not any(map(possible,(0,1))):ok=False;break
        if ok:nxt.add(seq);ex=seq
    print("size",k,dict(c),"also pair-P6-compatible",len(nxt),"example",ex,flush=True)
    prev=nxt
    if not prev:break

src=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using M=unsigned;using A=array<M,20>;
M B(int i){return 1u<<i;}M U(int n){return B(n)-1;}int w(M x){return __builtin_popcount(x);}int id(M x){return __builtin_ctz(x);}
#define E(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=id(_##i);true)
void add(A&a,int v,M x){a[v]=x;E(i,x)a[i]|=B(v);}
M comp(const A&a,M rem){M q=rem&-rem,s=q;while(q){int v=id(q);q&=q-1;M z=a[v]&rem&~s;s|=z;q|=z;}return s;}
bool hard(const A&a,M s){while(s&(s-1)){M del=0;E(i,s){M t=a[i]&s;E(j,t)if(!(t&~(a[j]|B(j)))){del=B(i);break;}if(del)break;}
 if(!del)return true;s^=del;}return false;}
bool difficult(const A&a,M s){while(s){M k=comp(a,s);if(hard(a,k))return true;s^=k;}return false;}
bool chain(const A&a,int u,M no,int k){M c=a[u]&~no;if(k==1)return c;E(j,c)if(chain(a,j,no|a[u]|B(j),k-1))return true;return false;}
bool p6(const A&a,int n){for(int i=0;i<n;++i)if(chain(a,i,B(i),5))return true;return false;}
bool fold(const A&a,int n){for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j && !(a[i]&~(a[j]|B(j))))return true;return false;}
string canon(const A&a,vector<M> cells){
 while(true){vector<M> nc;for(M c:cells){if(!(c&(c-1))){nc.push_back(c);continue;}map<string,M> split;
 E(i,c){string k;for(M t:cells)k+=char(w(a[i]&t));split[k]|=B(i);}for(auto&kv:split)nc.push_back(kv.second);}
 if(nc.size()==cells.size())break;cells.swap(nc);}
 int pos=-1,sz=100;for(int i=0;i<(int)cells.size();++i){int k=w(cells[i]);if(k>1&&k<sz){sz=k;pos=i;}}
 if(pos<0){string s(1,char(63+cells.size()));int k=0,v=0;for(int j=1;j<(int)cells.size();++j)for(int i=0;i<j;++i){
 v=v*2+!!(a[id(cells[i])]&cells[j]);if(++k==6){s+=char(63+v);v=k=0;}}if(k)s+=char(63+(v<<(6-k)));return s;}
 M c=cells[pos],done=0;string res;E(i,c){bool twin=false;E(j,done)if(!((a[i]^a[j])&~(B(i)|B(j)))){twin=true;break;}
 if(twin)continue;done|=B(i);auto t=cells;t[pos]^=B(i);t.insert(t.begin()+pos,B(i));auto s=canon(a,t);
 if(res.empty()||s<res)res=s;}return res;
}
bool one(const A&a,int n,M rob){M s[20],z[20];for(int i=0;i<n;++i)s[i]=rob&~(a[i]|B(i));
 while(true){for(int i=0;i<n;++i){if(!s[i])return true;M v=s[i];E(j,s[i])v|=a[j];z[i]=v;}
 bool ch=false;for(int i=0;i<n;++i){M v=s[i];E(j,a[i]|B(i))v&=z[j];ch|=v!=s[i];s[i]=v;}if(!ch)return false;}}
bool two(const A&a,int n,M rob){M l[20],s[20][20],z[20][20],t[20][20];
 for(int i=0;i<n;++i)l[i]=a[i]|B(i);for(int i=0;i<n;++i)for(int j=0;j<=i;++j)s[i][j]=rob&~(l[i]|l[j]);
 while(true){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];if(!v)return true;E(k,s[i][j])v|=a[k];z[i][j]=z[j][i]=v;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){M v=rob;E(k,l[j])v&=z[i][k];t[i][j]=v;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];E(k,l[i])v&=t[k][j];ch|=v!=s[i][j];s[i][j]=v;}if(!ch)return false;}}
vector<A> seeds(int f,int d){
 vector<A> prev(1);for(int n=1;n<=f;++n){vector<A> next;unordered_set<string> seen;
 for(A a:prev){M av=0;for(int i=0;i<n-1;++i)if(w(a[i])<d)av|=B(i);
 for(M x=av;;x=(x-1)&av){int z=w(x);bool ok=z<=d&&(n<f||z>0);
 for(int i=0;i<n-1&&ok;++i)ok=w(a[i])+!!(x&B(i))>=z;
 if(ok){A q=a;add(q,n-1,x);if(!p6(q,n)&&(n<f||difficult(q,U(n)))&&seen.insert(canon(q,{U(n)})).second)next.push_back(q);}
 if(!x)break;}}prev.swap(next);}return prev;
}
int h,d,f;set<string> answers;
struct Search{
 A a;M rob;vector<M> ms;vector<vector<int>> pv;int sel[8];
 void grow(A a,int t,int lo,M av){
  int v=f+1+t;
  if(t==d){if(comp(a,U(h))!=U(h)||fold(a,h))return;
   for(int i=0;i<h;++i)if(!difficult(a,U(h)&~(a[i]|B(i))))return;
   if(!two(a,h,U(h))){auto s=canon(a,{U(h)});if(answers.insert(s).second)cout<<"CORE "<<s<<endl;}return;}
  for(int z=lo;z<(int)ms.size();++z){M x=ms[z];if(x&~av)continue;M req=x|B(f),may=0;bool ok=true;
   for(int j=0;j<t;++j){int k=pv[sel[j]][z],i=f+1+j;if(w(a[i])==d)k&=1;if(!k){ok=false;break;}
   if(k==2)req|=B(i);if(k==3)may|=B(i);}
   if(!ok||w(req)>d)continue;
   for(M e=may;;e=(e-1)&may){if(w(req|e)<=d){A q=a;add(q,v,req|e);
    if(!p6(q,v+1)&&!one(q,v+1,rob)){
     sel[t]=z;M av2=av;E(i,x)if(w(q[i])==d)av2^=B(i);grow(q,t+1,z,av2);}}
    if(!e)break;}
  }
 }
 void run(A seed,M c){
  a=seed;rob=c;M av=0;for(int i=0;i<f;++i)if(w(a[i])<d)av|=B(i);
  for(M x=av;x;x=(x-1)&av){if(w(x)>=d)continue;A q=a;add(q,f+1,x|B(f));
   if(!p6(q,f+2)&&!one(q,f+2,c))ms.push_back(x);}
  int m=ms.size();pv.assign(m,vector<int>(m));for(int i=0;i<m;++i)for(int j=i;j<m;++j){
   A q=a;add(q,f+1,ms[i]|B(f));int val=0;
   for(int e=0;e<=1;++e){A l=q;add(l,f+2,ms[j]|B(f)|(e?B(f+1):0));bool ok=true;
   for(int k=0;k<f+3;++k)ok&=w(l[k])<=d;if(ok&&!p6(l,f+3)&&!one(l,f+3,c))val|=1<<e;}
   pv[i][j]=pv[j][i]=val;}
  grow(a,0,0,av);
 }
};
int main(int argc,char**argv){
 h=atoi(argv[1]);d=atoi(argv[2]);f=h-d-1;
 for(auto a:seeds(f,d))for(M s=U(f);s;){M c=comp(a,s);s^=c;if(hard(a,c)){Search t;t.run(a,c);}}
 cout<<"DONE "<<h<<" "<<d<<" "<<answers.size()<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'a.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','a.cpp','-o','a'],cwd=p,check=True)
    for h in range(10,14):
        for d in range(3,min(6,h-5)+1):
            try:
                z=subprocess.run(['./a',str(h),str(d)],cwd=p,capture_output=True,text=True,timeout=45,check=True)
                print(z.stdout.strip(),flush=True)
            except subprocess.TimeoutExpired as e:
                print("TIME LIMIT",h,d,(e.stdout or b'').decode()[-1800:],flush=True)
```
