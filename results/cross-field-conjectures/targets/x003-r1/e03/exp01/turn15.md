```python
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
from math import gcd, lcm
import base64, hashlib, shutil, struct, subprocess, tempfile, zlib
from pathlib import Path

# Reopen every shape left unfinished by turn 14. Add a direct leaf that
# uses the EXACT primal-dual pairing to bound the two lengths jointly.
# For supports sigma,tau, let k=sigma.tau, z=n.m and t=|Bn|_2|B^-T m|_2.
# Rescale the witnesses inversely to have equal Euclidean length. By AM-GM
# and the sum-of-singular-values bound on the resulting two-column trace,
# 2*length_product <= 3t+kz+sqrt((9-k^2)(t^2-z^2)).
# Unlike multiplying two interval maxima, this keeps their angle fixed.
old=int.from_bytes(zlib.decompress(base64.b85decode(
    "c-s5_9}0f|CzbUXix?d2hl<tzw}-3SUyMaBLKX`PCj0rnbTN!23>TA!n`aMYeTUoj{l7e_x_UV4H_)*C0>v=pf)Kq3R{i(?#uzN1y&zUG$SOey3v3DilZhON")),"little")
todo=[j for j in range(2560) if not (old>>j)&1]
assert len(todo)==203
L=[v for v in product((-1,0,1),repeat=3) if v>(0,0,0)]
L += [tuple(-x for x in v) for v in L]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
cat=set()
for i in range(13):
    ms=[j for j in range(26) if dot(L[i],L[j])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            cat.update([((i,),m),(m,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)):continue
    ms=[j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
    cat.update((p,m) for m in combinations(ms,2))
cat=sorted(cat)
vec=L.copy();tests=[];rules=[]
for p,m in cat:
    assert all(dot(L[i],L[j])==1 for i in p for j in m)
    g=[]
    if len(p)==len(m)==2:
        for s,(i,j) in enumerate((p,m)):
            g.extend([(s,L[i],sub(L[i],L[j])),(s,L[j],sub(L[j],L[i]))])
    else:
        s=int(len(m)==1);n=L[(p,m)[s][0]];v=[L[i] for i in (m,p)[s]]
        det=dot(v[0],cross(v[1],v[2]))
        assert det
        for i in range(3):
            c=cross(v[i-2],v[i-1])
            g.append((s,n,tuple(x if det>0 else -x for x in c)))
    gi=[]
    for s,a,b in g:
        for x in (a,b):
            if x not in vec:vec.append(x)
        t=(s,vec.index(a),vec.index(b))
        if t not in tests:tests.append(t)
        gi.append(tests.index(t))
    def ids(s,t):
        u=[26*s+i for i in t] if len(t)>1 else []
        return u+[52]*(3-len(u))
    rules.append(ids(0,p)+ids(1,m)+gi+[-1]*(4-len(gi)))

E=8192
# Rigorous integral threshold for squared t (in units 1/E^4). Two
# squarings, with sign guards, avoid square-root rounding at equality.
def joint(z,k,T):
    A=6-k*z; H=E**4
    if A<0 or 9*T>A*A*H:return False
    B=k*k*T+(A*A+(9-k*k)*z*z)*H
    return B*B>=36*A*A*T*H
limits=[]
for z in range(-3,4):
    row=[]
    for h in range(4):
        k=3-2*h;lo=z*z*E**4;hi=32*E**4
        if not joint(z,k,lo):row.append(-1);continue
        while hi-lo>1:
            t=(lo+hi)//2
            if joint(z,k,t):lo=t
            else:hi=t
        assert joint(z,k,lo) and not joint(z,k,lo+1)
        row.append(lo)
    limits.append(row)
tables=("\n".join(" ".join(map(str,row)) for tab in
                  ([(len(vec),len(tests),len(rules))],vec,tests,rules,limits,[todo]) for row in tab)+"\n").encode()

CPP=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <memory>
#include <vector>
#include <chrono>
using namespace std; using ll=long long;
constexpr int W=576*64,E=8192;
struct I{int l,h;}; using V=array<I,3>;using B=array<I,5>;using V3=array<int,3>;
struct Rule{int a[6],g[4];};vector<V3> vec,gram;vector<Rule> rule;
ll th[7][4];int ham[256][256];
int mx(I t){return max(-t.l,t.h);}
ll sq(ll a){return a*a;}
ll rt(ll x){if(x<=0)return 0;ll u=sqrt((double)x);while(sq(u)>x)--u;while(sq(u+1)<=x)++u;return u;}
ll cr(ll x){return x>0?rt(x-1)+1:0;}
ll fl(ll x,ll d){assert(d>0);return x<0?-((-x+d-1)/d):x/d;}
I quo(ll l,ll h,ll d,ll t){
    return {int(fl(E*l,l>=0?t:d)),int(-fl(-E*h,h>=0?d:t))};
}
pair<ll,ll> mul(ll a,ll b,ll c,ll d){
    ll p=a*c,q=a*d,r=b*c,s=b*d;return {min({p,q,r,s}),max({p,q,r,s})};
}
V image(const B&b,int s,int i){
    auto [a,f,c,r,h]=b;auto [n,m,k]=vec[i];
    auto lin=[](I t,int n){return make_pair(min(ll(t.l)*n,ll(t.h)*n),max(ll(t.l)*n,ll(t.h)*n));};
    ll w2=sq(W);
    if(!s){
        auto [aa,aa1]=lin(a,m);auto [bb,bb1]=lin(f,k);auto [cc,cc1]=lin(c,k);
        auto [y,Y]=mul(W*m+cc,W*m+cc1,r.l,r.h);auto [z,Z]=lin(h,k);
        return {quo(W*n+aa+bb,W*n+aa1+bb1,W,W),quo(y,Y,w2,w2),quo(z,Z,W,W)};
    }
    auto [aa,aa1]=lin(a,n);auto [bb,bb1]=lin(f,n);ll l=W*m-aa1,u=W*m-aa;
    auto [v,V]=mul(-u,-l,c.l,c.h);
    return {I{E*n,E*n},quo(l,u,r.l,r.h),quo(w2*k-W*bb1+v,w2*k-W*bb+V,ll(W)*h.l,ll(W)*h.h)};
}
struct Lab{int x[3],w[3],e=0,eu;ll d=0;};
struct S{
    B raw,b;Lab lab[26];int axis=0,span=0,mid=0,cut=0;
    vector<int> act;vector<array<int,3>> joints;bool prepared=false;
    unique_ptr<S> kids[2];
    S(B a):raw(a),b(a){
        I &A=b[0],&Bv=b[1],&C=b[2],&R=b[3],&H=b[4];
        ll w2=sq(W),den=w2-sq(C.h);
        for(int iter=0;iter<4;iter++){
            R.l=max<ll>(R.l,rt(w2-sq(A.h)));A.l=max<ll>(A.l,rt(w2-sq(R.h)));
            ll t=sq(H.h)*w2,u=rt(t/den);R.h=min<ll>(R.h,u+(sq(u)*den<t));
            if(R.l>R.h){cut=65016;return;}
            C.l=max<ll>(C.l,rt(w2*(sq(R.l)-sq(H.h))/sq(R.l)));
            H.l=max<ll>(H.l,rt(sq(R.l)*den/w2));
            ll t2=sq(ll(R.h)*C.h);
            H.l=max<ll>(H.l,rt(((w2-sq(mx(Bv)))*w2-t2)/w2));
            ll k=rt(((w2-sq(H.h))*w2-t2)/w2);
            if(Bv.l>=0)Bv.l=max<ll>(Bv.l,k);else if(Bv.h<=0)Bv.h=min<ll>(Bv.h,-k);
            for(I z:b)if(z.l>z.h){cut=65016;return;}
        }
        if(sq(H.h)*w2<sq(R.l)*den){cut=65016;return;}
        if(6*H.l>=3*W && sq(6*H.l-3*W)>=8*w2){cut=65017;return;}
        for(int i=0;i<26;i++){
            int side=i/13;V p=image(b,side,i%13);Lab &a=lab[i];
            for(int j=0;j<3;j++){
                a.x[j]=p[j].h+p[j].l;a.w[j]=p[j].h-p[j].l;a.e+=mx(p[j]);a.d+=sq(mx(p[j]));
            }
            if(side){
                // For fixed a endpoint, maximize the y,z coordinates with
                // the same a. Separate convexity guarantees endpoint coverage.
                ll m=0;for(int u:{A.l,A.h}){auto bx=b;bx[0]={u,u};
                    V w=image(bx,1,i%13);m=max(m,sq(mx(w[0]))+sq(mx(w[1]))+sq(mx(w[2])));}
                a.d=min(a.d,m);
            }
            if(!side && a.d<sq(E)){cut=65001+i;return;} a.eu=cr(3*a.d);
        }
        for(int j=0;j<5;j++){int t=(j>=3?2:1)*(b[j].h-b[j].l);
            if(t>span){span=t;axis=j;mid=(b[j].h+b[j].l)/2;}}
    }
    void prepare(){
        if(prepared)return;prepared=true;
        V a[2][256];assert(vec.size()<=256);
        for(int s=0;s<2;s++)for(int j=0;j<(int)vec.size();j++)a[s][j]=image(b,s,j);
        vector<bool> ok;
        for(auto [s,i,j]:gram){
            ll l=0;for(int k=0;k<3;k++){
                I p=a[s][i][k],q=a[s][j][k];l+=mul(p.l,p.h,q.l,q.h).first;}
            ok.push_back(l>=0);
        }
        for(int i=0;i<(int)rule.size();i++){bool good=true;
            for(int j:rule[i].g)if(j>=0&&!ok[j])good=false;if(good)act.push_back(i);}
        for(int i=0;i<13;i++)for(int j=0;j<13;j++){
            ll n=lab[i].d*lab[13+j].d;
            int z=0,m=0;for(int k=0;k<3;k++)z+=vec[i][k]*vec[j][k];
            for(int k=0;k<4;k++)if(n<=th[z+3][k])m|=1<<k;
            if(m)joints.push_back({i,j,m});
        }
    }
    S& kid(int k){if(!kids[k]){auto z=raw;assert(z[axis].l<mid&&mid<z[axis].h);
        if(k)z[axis].l=mid;else z[axis].h=mid;kids[k]=make_unique<S>(z);}return *kids[k];}
};
struct Q{
    int n;V3 p;bool bad=false;int d[7][3],ad[7][3];unique_ptr<Q> kids[8];
    Q(int n,V3 p):n(n),p(p){
        int sum=0;for(int i:p){int t=max({0,i,-1-i});sum+=t;if(sq(n+t)>2*sq(n))bad=true;}
        if(sum>n)bad=true;if(bad)return;
        ll w=2*n,x=2*p[0]+1,y=2*p[1]+1,z=2*p[2]+1,h=w*w+x*x+y*y+z*z;
        ll M[3][3]={{w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)},
                    {2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)},
                    {2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z}};
        for(int i=0;i<7;i++)for(int j=0;j<3;j++){
            ll v=i>=4?M[i-4][j]:M[0][j]+(i&2?1:-1)*M[1][j]+(i&1?1:-1)*M[2][j];
            d[i][j]=fl(2*E*v+h,2*h);ad[i][j]=abs(d[i][j]);}
    }
    Q& kid(int k){if(!kids[k]){V3 t;for(int j=0;j<3;j++)t[j]=2*p[j]+((k>>(2-j))&1);
        kids[k]=make_unique<Q>(2*n,t);}return *kids[k];}
};
inline I proj(const Lab&a,const Q&q,int d){
    ll c=0,e=a.e;for(int j=0;j<3;j++){c+=ll(q.d[d][j])*a.x[j];e+=ll(q.ad[d][j])*a.w[j];}
    return {int(fl(c-e,2*E)),int(-fl(-c-e,2*E))};
}
int length(const Lab&a,const Q&q){
    int lo=0,hi=0;for(int k=0;k<4;k++){I v=proj(a,q,k);lo=max({lo,v.l,-v.h});hi=max(hi,mx(v));}
    return min(a.eu,hi+int((cr(3*max(0LL,3*a.d-sq(lo)))+q.n-1)/q.n));
}
int at,minusRule,plusRule;
int cert(S&s,Q&q){
    int best[2]={100*E,100*E},i0[2]={};
    static int order[13]={8,0,2,1,3,4,5,6,7,9,10,11,12};
    for(int u=0;u<13;u++){
        for(int t=0;t<2;t++){
            int j=t?u:order[u];int a=length(s.lab[13*t+j],q);
            if(a<best[t]){best[t]=a;i0[t]=j;}}
        if(ll(best[0])*best[1]<=3*sq(E))return 1+13*i0[0]+i0[1];
    }
    s.prepare();
    constexpr int bit[3]={170,204,240};
    int pos[53],no[53],yes[53],atom[53],poss[26];
    atom[52]=-1;pos[52]=no[52]=yes[52]=255;
    for(int i=0;i<26;i++){
        Lab&a=s.lab[i];int err=(a.eu+q.n-1)/q.n,f=255,g=255,p=255,c=0,j0=-1;
        for(int k=0;k<3;k++){
            I v=proj(a,q,4+k);v.l-=err;v.h+=err;
            if(v.l>0)p&=bit[k];if(v.h<0)p&=~bit[k];
            if(v.l<0&&v.h>0){c++;j0=k;continue;}
            if(v.h>0){f&=bit[k];g&=~bit[k];}
            if(v.l<0){f&=~bit[k];g&=bit[k];}
        }
        poss[i]=p;int j=(i/13)*26+i%13;
        atom[j]=atom[j+13]=c==0?-1:c==1?3*i+j0:-2;
        pos[j]=c?0:f;pos[j+13]=c?0:g;
        if(!c){no[j]=yes[j]=f;no[j+13]=yes[j+13]=g;}
        else if(c==1){int h=bit[j0];no[j]=f&~h;yes[j]=f&h;no[j+13]=g&h;yes[j+13]=g&~h;}
    }
    for(auto [i,j,m]:s.joints)if(!(ham[poss[i]][poss[13+j]]&~m))return 2000+13*i+j;
    int a0[78]={},a1[78]={};
    for(int i:s.act){
        int id=-1,l[2]={255,255},h[2]={255,255};bool bad=false;
        for(int j=0;j<6;j++){
            int x=rule[i].a[j],k=atom[x];
            if(k==-2||(k>=0&&id>=0&&id!=k)){bad=true;break;}
            if(k>=0)id=k;l[j/3]&=no[x];h[j/3]&=yes[x];
            if(!l[j/3]&&!h[j/3]){bad=true;break;}
        }
        if(bad)continue;
        if(id==-1&&l[0]&&l[1])return 170+i;
        if(id>=0){if(l[0]&&l[1])a0[id]=i+1;if(h[0]&&h[1])a1[id]=i+1;
            if(a0[id]&&a1[id]){at=id;minusRule=a0[id]-1;plusRule=a1[id]-1;return 64000;}}
    }
    return 0;
}
vector<uint16_t> bytes;ll countAll[10]={};int splits,shapeid,open=0,firsts=0;
void walk(S&s,Q&q,int dep){
    int id=q.bad?65000:s.cut?s.cut:cert(s,q);
    if(id){bytes.push_back(id);
        if(id==64000){bytes.push_back(at);bytes.push_back(minusRule);bytes.push_back(plusRule);}
        ++countAll[id==65000?0:id==65017?2:id>=65001?1:id==64000?5:id>=2000?3:id>=170?4:2];return;}
    if(dep>=34||splits>=3500||(!s.span&&q.n>=4096)){
        bytes.push_back(0);++countAll[dep>=34?8:9];++open;
        if(firsts<10){++firsts;cout<<"G "<<shapeid<<" "<<dep<<" "<<splits;
            for(I z:s.raw)cout<<" "<<z.l<<" "<<z.h;cout<<" "<<q.n;for(int z:q.p)cout<<" "<<z;cout<<"\n";}
        return;
    }
    ++splits;
    if(3LL*W>=ll(q.n)*s.span&&q.n<4096){bytes.push_back(65105);++countAll[7];
        for(int k=0;k<8;k++)walk(s,q.kid(k),dep+1);}
    else if(s.raw[s.axis].l<s.mid&&s.mid<s.raw[s.axis].h){bytes.push_back(65100+s.axis);++countAll[6];
        walk(s.kid(0),q,dep+1);walk(s.kid(1),q,dep+1);}
    else{bytes.push_back(0);++countAll[9];++open;}
}
int main(int argc,char**argv){
    int nv,ng,nr;cin>>nv>>ng>>nr;vec.resize(nv);gram.resize(ng);rule.resize(nr);
    for(auto &x:vec)for(int &z:x)cin>>z;for(auto &x:gram)for(int &z:x)cin>>z;
    for(auto &r:rule){for(int &z:r.a)cin>>z;for(int &z:r.g)cin>>z;}
    for(auto &row:th)for(ll &v:row)cin>>v;
    for(int a=0;a<256;a++)for(int b=0;b<256;b++)for(int i=0;i<8;i++)if(a>>i&1)
        for(int j=0;j<8;j++)if(b>>j&1)ham[a][b]|=1<<__builtin_popcount(i^j);
    vector<int> ends[5]={{0,72,144,216,288},{-288,-216,-144,-72,0,72,144,216,288},
        {0,72,144,216,288},{495,504,540,576,612,648},{432,468,504,540,560}};
    FILE*f=fopen(argv[1],"wb");assert(f);auto start=chrono::steady_clock::now();
    vector<unique_ptr<Q>> qs;
    for(int i=-4;i<4;i++)for(int j=-4;j<4;j++)for(int k=-4;k<4;k++)qs.push_back(make_unique<Q>(8,V3{i,j,k}));
    int seen=0;while(cin>>shapeid){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>208)break;
        int n=shapeid;B b;for(int j=4;j>=0;j--){int d=ends[j].size()-1,t=n%d;n/=d;b[j]={64*ends[j][t],64*ends[j][t+1]};}
        S s(b);bytes.clear();open=0;for(auto &q:qs){splits=0;walk(s,*q,0);}
        uint32_t h[2]={(uint32_t)shapeid,(uint32_t)bytes.size()};fwrite(h,4,2,f);fwrite(bytes.data(),2,bytes.size(),f);
        if(open)cout<<"U "<<shapeid<<" "<<open<<"\n";
        if(++seen%4==0)for(auto &q:qs)for(auto &k:q->kids)k.reset();
    }
    assert(!fclose(f));cout<<"COUNTS";for(ll x:countAll)cout<<" "<<x;cout<<endl;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(CPP)
    subprocess.run([cc,"-O3","-std=c++17","-march=native",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    r=subprocess.run([str(p/"s"),str(p/"forest")],input=tables,capture_output=True,check=True,timeout=238)
    output=r.stdout.decode().splitlines()
    print("chart/KZ/separate direct/joint direct/hull/signed/shape split/octree split/depth gap/budget gap:",
          [x for x in output if x.startswith("COUNTS")])
    sha=hashlib.sha256();closed=[];unfinished={};sz=0
    with (p/"forest").open("rb") as f:
        while h:=f.read(8):
            idx,n=struct.unpack("<II",h);raw=f.read(2*n);assert len(raw)==2*n
            sha.update(h+raw);sz+=8+len(raw)
            a=iter(struct.iter_unpack("<H",raw));roots=512;gap=0
            for (k,) in a:
                assert roots>0;roots-=1
                if k==65105:roots+=8
                elif 65100<=k<65105:roots+=2
                elif k==64000:
                    atom,lo,hi=[next(a)[0] for _ in range(3)]
                    assert atom<78 and max(lo,hi)<len(cat)
                elif not k:gap+=1
                else:assert 1<=k<170+len(cat) or 2000<=k<2169 or 65000<=k<=65013 or k in (65016,65017)
            assert roots==0
            if gap:unfinished[idx]=gap
            else:closed.append(idx)
    print("Newly closed",len(closed),"unfinished",len(unfinished),"not processed",203-len(closed)-len(unfinished),
          "serialized bytes",sz,"SHA256",sha.hexdigest())
    print("Unresolved shape IDs and gap counts:",unfinished)
    covered=old|sum(1<<j for j in closed)
    print("Global closed-shape bitset:",base64.b85encode(zlib.compress(covered.to_bytes(320,"little"),9)).decode(),
          "total",covered.bit_count(),"/ 2560")
    for line in [x for x in output if x.startswith("G ")][:3]:
        v=list(map(int,line.split()[1:]));idx,dep,sp=v[:3];v=v[3:]
        a,b,c,r,s=[F(v[j]+v[j+1],2*576*64) for j in range(0,10,2)]
        w=2*v[10];x,y,z=(2*j+1 for j in v[11:])
        R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
           (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
           (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
        U=[tuple(F(dot(row,t)) for row in R) for t in ((1,0,0),(a,r,0),(b,r*c,s))]
        scale=lcm(*(x.denominator for col in U for x in col))
        B=[tuple(int(t*scale) for t in col) for col in U]
        g=gcd(*(t for col in B for t in col));B=[tuple(t//g for t in col) for col in B]
        C=[cross(B[j-2],B[j-1]) for j in range(3)];D=dot(B[0],C[0])
        assert D>0 and all(dot(B[i],C[j])==D*(i==j) for i,j in product(range(3),repeat=2))
        def sv(U,V):
            ub=min(sum(map(abs,col)) for col in U)
            bb=[ub*max(map(abs,col))//D for col in V]
            return min((sum(abs(dot(n,row)) for row in zip(*U)),n) for n in
                       product(*(range(-b,b+1) for b in bb)) if n>(0,0,0)),bb
        (P,n),pb=sv(B,C);(Q,m),qb=sv(C,B)
        print("Gap",idx,"depth",dep,"splits",sp,"box",v,"exact product",F(P*Q,D),
              "B columns,D,P,Q,labels,bounds",B,D,P,Q,n,m,pb,qb,
              "COUNTEREXAMPLE" if P*Q>3*D else "not a counterexample")
```
