```python
from itertools import combinations, product
from collections import Counter
import subprocess, tempfile
from pathlib import Path

def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
E=255
A,B=map(mask,('15','37'))
L=[s for s in range(256) if s.bit_count()==2]
pairs=list(map(mask,('15','26','37','48')))
Q=[i|j for i,j in combinations(pairs,2) if i|j!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+[1<<i for i in range(8)]+L+H+[E]
var=[s for s in L if s not in (A,B)]+H
idx={s:i for i,s in enumerate(var)}
rows=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G): continue
    blocks=[s^U for s in F if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path); d[G]-=1; d[U]-=len(path)-1
            if all(sum(k for s,k in d.items() if sub(t,s))==0 for t in (A,B)):
                rows.add((tuple(sorted((idx[s],k) for s,k in d.items() if s in idx and k)),-3*d[E]))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest): walk(rest^z,path+[z|U])
    walk(U^G,[])
rows.discard(((),0))
group=[]
for sw,ot in product(range(2),repeat=2):
    order=[2,1,0,3] if sw else [0,1,2,3]
    if ot:order[1],order[3]=order[3],order[1]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append([idx[sum(ip[i] for i in range(8) if s>>i&1)] for s in var])
data=[len(rows),*var]
for r,b in sorted(rows):
    data.extend([len(r),b])
    for i,k in r:data.extend([i,k])
for p in group:data.extend(p)
source=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <map>
#include <queue>
#include <vector>
using namespace std;
constexpr int N=67,A=17,B=68;
using State=array<signed char,N>;
struct Box{State l{},h;Box(){h.fill(3);}};
struct Row{vector<pair<int,int>> t;int b;};
vector<Row> rr;
vector<int> touch[N],inc[26],mp;
int f[N],perm[64][N],typ[N][2],nl=0;
long long profiles=0,stages=0,neg=0,neg10=0;
int maxm=0,minp=10000,minpq=10000,maxstrip=0;
map<int,long long> bym,histline;
bool fix(Box& x,int i,int l,int h){
    x.l[i]=max<int>(x.l[i],l);x.h[i]=min<int>(x.h[i],h);return x.l[i]<=x.h[i];
}
bool propagate(Box& x){
    int q[512];bool queued[512]={};int j=0,k=0;
    auto push=[&](int a){if(!queued[a]){queued[a]=true;q[k++&511]=a;}};
    for(int a=0;a<(int)rr.size();++a)push(a);
    while(j<k){
        int a=q[j++&511];queued[a]=false;auto&r=rr[a];
        int slack=r.b;
        for(auto [i,c]:r.t)slack-=c*(c>0?x.l[i]:x.h[i]);
        if(slack<0)return false;
        for(auto [i,c]:r.t){
            if(c>0){int h=x.l[i]+slack/c;if(h>=x.h[i])continue;x.h[i]=h;}
            else{int l=x.h[i]-slack/(-c);if(l<=x.l[i])continue;x.l[i]=l;}
            for(int z:touch[i])push(z);
        }
    }
    return true;
}
int c2(int i){return i*(i-1)/2;}
bool canonical(const Box&x,bool near){
    State v{};for(int i=0;i<26;i++)v[i]=x.l[i]>=2?x.l[i]:0;
    if(near)for(int i:mp)v[i]=x.l[i]>=2?x.l[i]:0;
    for(auto&p:perm){
        bool skip=false;
        // The near stage inherits a canonical line profile; lex order puts lines first.
        for(int i=0;i<(near?N:26);i++){
            if(v[p[i]]<v[i])return false;
            if(v[p[i]]>v[i]){skip=true;break;}
        }
        (void)skip;
    }return true;
}
void evaluate(const Box&x){
    if(!canonical(x,true))return;
    ++stages;
    int m[2]={},p=0,w[N]={};
    for(int i=0;i<N;i++){
        for(int t=0;t<2;t++)if(typ[i][t])m[t]+=c2(x.l[i]);
        if(i>=26||x.l[i]<2)continue;
        int b=x.l[i],k=inc[i].size();
        p+=(-2-(k-1)*b)*c2(b)+(k-1)*(b==3);
        for(int h:inc[i])w[h]+=c2(b);
    }
    for(int h=26;h<N;h++){
        int z=10000;
        for(int c=x.l[h];c<=x.h[h];c++)z=min(z,w[h]*c-(c==3));
        p+=z;
    }
    maxm=max({maxm,m[0],m[1]});minp=min(minp,p);
    int q=p+12-2*(m[0]+m[1]);minpq=min(minpq,q);
    auto P=[&](int u,int v){return p+(1-m[0])*u+(1-m[1])*v+2*u*v;};
    bool inf=m[0]>=6||m[1]>=6;
    if(inf||q<0)++neg;
    if(inf||min(P(2,8),P(8,2))<0){
        ++neg10;bym[max(m[0],m[1])]++;
        for(int u=2;u<=100;u++)
            if((2*u+1-m[1]<0 || P(u,max(u,10-u))<0) ||
               (2*u+1-m[0]<0 || P(max(u,10-u),u)<0))maxstrip=max(maxstrip,u);
    }
}
void near(Box x,int j){
    if(j==(int)mp.size()){evaluate(x);return;}
    int i=mp[j];
    for(int z:{0,2,3}){
        Box y=x;if(fix(y,i,z,z?z:1)&&propagate(y))near(y,j+1);
    }
}
void heavy(Box x,int start){
    // Visit each support exactly once; previous coordinates are already decided.
    Box y=x;bool ok=true;
    for(int j=start;j<26;j++)ok &=fix(y,j,0,1);
    if(ok&&propagate(y)&&canonical(y,false)){
        ++profiles;int n=0;for(int j=0;j<26;j++)n+=y.l[j]>=2;
        histline[n]++;near(y,0);
    }
    for(int i=start;i<26;i++){
        for(int b:{2,3}){
            Box z=x;if(fix(z,i,b,b)&&propagate(z))heavy(z,i+1);
        }
        if(!fix(x,i,0,1)||!propagate(x))break;
    }
}
int main(){
    int nr;cin>>nr;rr.resize(nr);assert(nr<512);
    for(auto&v:f)cin>>v;
    for(int a=0;a<nr;a++){
        int s;cin>>s>>rr[a].b;
        while(s--){int i,k;cin>>i>>k;rr[a].t.emplace_back(i,k);touch[i].push_back(a);}
    }
    for(auto&p:perm)for(int&v:p)cin>>v;
    for(int i=0;i<26;i++)
        for(int h=26;h<N;h++)if((f[h]&f[i])==f[i])inc[i].push_back(h);
    for(int t=0;t<2;t++){
        int T=t?B:A;
        for(int h=26;h<N;h++)if((f[h]&T)==T){typ[h][t]=1;mp.push_back(h);}
        for(int i=0;i<26;i++){
            typ[i][t]=1;for(int h:inc[i])if(typ[h][t])typ[i][t]=0;
        }
    }
    heavy(Box(),0);
    cout<<"heavy-line orbits "<<profiles<<" by support size:";
    for(auto [k,v]:histline)cout<<" "<<k<<":"<<v;
    cout<<"\nline/near-plane projection orbits "<<stages<<" max m "<<maxm
        <<" lower bounds P(R), P(2,2): "<<minp<<" "<<minpq
        <<"\npossibly negative anywhere "<<neg<<"; possibly negative for u+v>=10 "<<neg10
        <<"; largest possibly negative smaller mark "<<maxstrip<<"\n";
    for(auto [k,v]:bym)cout<<"max(mA,mB)="<<k<<" : "<<v<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'search.cc').write_text(source)
    subprocess.run(['c++','-std=c++17','-O3',str(p/'search.cc'),'-o',str(p/'search')],check=True)
    subprocess.run([str(p/'search')],input=' '.join(map(str,data)),text=True,check=True)
```
