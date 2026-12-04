```python
from itertools import product, combinations
from pathlib import Path
from math import gcd
from fractions import Fraction
import hashlib, struct, tempfile, subprocess, shutil, zlib, base64

# Apply signed-coordinate leaves to the entire KZ root, not just shape 1967.
# A root budget is deterministic. A budget exit is an explicit zero leaf,
# never an infeasibility certificate. Store the complete preorder stream.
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
vec=L.copy(); tests=[]; rules=[]
for P,M in cat:
    g=[]
    if len(P)==len(M)==2:
        for side,t in enumerate((P,M)):
            a,b=(L[j] for j in t)
            g.extend([(side,a,sub(a,b)),(side,b,sub(b,a))])
    else:
        side=int(len(M)==1)
        n=L[(P,M)[side][0]]
        v=[L[j] for j in (M,P)[side]]
        d=dot(v[0],cross(v[1],v[2]))
        for i in range(3):
            c=cross(v[i-2],v[i-1])
            g.append((side,n,tuple(t if d>0 else -t for t in c)))
    assert all(dot(L[i],L[j])==1 for i in P for j in M)
    gg=[]
    for s,a,b in g:
        for t in (a,b):
            if t not in vec:vec.append(t)
        t=(s,vec.index(a),vec.index(b))
        if t not in tests:tests.append(t)
        gg.append(tests.index(t))
    def ids(s,t):
        x=[26*s+i for i in t] if len(t)>1 else []
        return x+[52]*(3-len(x))
    rules.append(ids(0,P)+ids(1,M)+gg+[-1]*(4-len(gg)))
tables=("\n".join(" ".join(map(str,row)) for tab in
                  ([(len(vec),len(tests),len(rules))],vec,tests,rules) for row in tab)+"\n").encode()

cpp=r'''
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <memory>
#include <fstream>
#include <chrono>
using namespace std;
using ll=long long;
constexpr int W=576*64,E=32768;
struct I{int l,h;};
using Box=array<I,5>;
using Cube=array<int,3>;
struct Rule{int a[6],g[4];};
vector<Cube> v,gs;vector<Rule> rules;
inline ll sq(ll a){return a*a;}
inline ll root(ll a){
    if(a<=0)return 0;
    ll u=sqrt(double(a));while(sq(u)>a)--u;while(sq(u+1)<=a)++u;return u;
}
inline ll cr(ll a){return a>0?root(a-1)+1:0;}
inline ll fl(ll n,ll d){assert(d>0);return n<0?-((-n+d-1)/d):n/d;}
inline int ma(I x){return max(-x.l,x.h);}
I quo(ll l,ll h,ll d,ll t){
    return {int(fl(E*l,l>=0?t:d)),int(-fl(-E*h,h>=0?d:t))};
}
pair<ll,ll> mul(ll a,ll b,ll c,ll d){
    ll p=a*c,q=a*d,r=b*c,s=b*d;
    return {min(min(p,q),min(r,s)),max(max(p,q),max(r,s))};
}
using V=array<I,3>;
struct Lab{int mid[3],wid[3],err,eu;ll norm;};
struct Shape{
    Box raw,b;int cut=0,axis=0,span=0,mid=0;
    Lab lab[26];unique_ptr<Shape> ch[2];
    bool built=false;vector<int> active;
    Shape(Box raw):raw(raw),b(raw){
        I &a=b[0],&bb=b[1],&c=b[2],&r=b[3],&s=b[4];
        ll w2=sq(W),den=w2-sq(c.h);
        for(int pass=0;pass<4;++pass){
            r.l=max<ll>(r.l,root(w2-sq(a.h)));
            a.l=max<ll>(a.l,root(w2-sq(r.h)));
            ll t=sq(s.h)*w2, u=root(t/den);
            r.h=min<ll>(r.h,u+(sq(u)*den<t));
            if(r.l>r.h){cut=65016;return;}
            c.l=max<ll>(c.l,root(w2*(sq(r.l)-sq(s.h))/sq(r.l)));
            s.l=max<ll>(s.l,root(sq(r.l)*den/w2));
            ll t2=sq(ll(r.h)*c.h);
            s.l=max<ll>(s.l,root(((w2-sq(ma(bb)))*w2-t2)/w2));
            ll bm=root(((w2-sq(s.h))*w2-t2)/w2);
            if(bb.l>=0)bb.l=max<ll>(bb.l,bm);
            else if(bb.h<=0)bb.h=min<ll>(bb.h,-bm);
            for(I t:b)if(t.l>t.h){cut=65016;return;}
        }
        if(sq(s.h)*w2<sq(r.l)*den){cut=65016;return;}
        if(6*s.l>=3*W && sq(6*s.l-3*W)>=8*w2){cut=65017;return;}
        for(int i=0;i<13;++i)for(int side=0;side<2;++side){
            V t=image(side,i);auto &d=lab[13*side+i];d.norm=0;d.err=0;
            for(int j=0;j<3;++j){
                I z=t[j];d.mid[j]=z.l+z.h;d.wid[j]=z.h-z.l;
                d.norm+=sq(ma(z));d.err+=ma(z);
            }
            if(!side && d.norm<sq(E)){cut=65001+i;return;}
            d.eu=cr(3*d.norm);
        }
        for(int j=0;j<5;++j){
            int d=(b[j].h-b[j].l)*(j>=3?2:1);
            if(d>span){span=d;axis=j;mid=(b[j].h+b[j].l)/2;}
        }
    }
    V image(int side,int i)const{
        auto [n,m,k]=v[i];auto [a,bb,c,r,s]=b;ll w2=sq(W);
        auto lin=[](I t,int n){return make_pair(min(ll(t.l)*n,ll(t.h)*n),max(ll(t.l)*n,ll(t.h)*n));};
        if(!side){
            auto [al,ah]=lin(a,m);auto [bl,bh]=lin(bb,k);auto [cl,ch]=lin(c,k);
            auto [yl,yh]=mul(W*m+cl,W*m+ch,r.l,r.h);auto [zl,zh]=lin(s,k);
            return {quo(W*n+al+bl,W*n+ah+bh,W,W),quo(yl,yh,w2,w2),quo(zl,zh,W,W)};
        }
        auto [al,ah]=lin(a,n);auto [bl,bh]=lin(bb,n);
        ll l=W*m-ah,h=W*m-al;auto [zl,zh]=mul(-h,-l,c.l,c.h);
        return {I{E*n,E*n},quo(l,h,r.l,r.h),quo(w2*k-W*bh+zl,w2*k-W*bl+zh,ll(W)*s.l,ll(W)*s.h)};
    }
    void hulls(){
        if(built)return;built=true;
        vector<V> img[2];for(int s=0;s<2;++s)for(int i=0;i<(int)v.size();++i)img[s].push_back(image(s,i));
        vector<bool> ok;
        for(auto [s,i,j]:gs){
            ll l=0;for(int z=0;z<3;++z){
                I a=img[s][i][z],b=img[s][j][z];l+=mul(a.l,a.h,b.l,b.h).first;
            }ok.push_back(l>=0);
        }
        for(int i=0;i<(int)rules.size();++i){
            bool good=true;for(int g:rules[i].g)if(g>=0&&!ok[g])good=false;
            if(good)active.push_back(i);
        }
    }
    Shape& child(int k){
        if(!ch[k]){auto z=raw;assert(z[axis].l<mid&&mid<z[axis].h);
            if(k)z[axis].l=mid;else z[axis].h=mid;ch[k]=make_unique<Shape>(z);}
        return *ch[k];
    }
};
struct Ori{
    int N;Cube c;bool outside;int u[7][3],au[7][3];unique_ptr<Ori> ch[8];
    Ori(int n,Cube p):N(n),c(p),outside(false){
        int sum=0;for(int i:p){int m=max({0,i,-1-i});sum+=m;if(sq(N+m)>2*sq(N))outside=true;}
        if(sum>N)outside=true;if(outside)return;
        ll w=2*N,x=2*p[0]+1,y=2*p[1]+1,z=2*p[2]+1,H=w*w+x*x+y*y+z*z;
        ll M[3][3]={{w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)},
                    {2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)},
                    {2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z}};
        for(int d=0;d<7;++d)for(int j=0;j<3;++j){
            ll h=d>=4?M[d-4][j]:M[0][j]+(d&2?1:-1)*M[1][j]+(d&1?1:-1)*M[2][j];
            u[d][j]=fl(2*E*h+H,2*H);au[d][j]=abs(u[d][j]);
            assert(abs(2*(ll(u[d][j])*H-E*h))<=H);
        }
    }
    Ori& child(int k){
        if(!ch[k]){Cube p;for(int j=0;j<3;++j)p[j]=2*c[j]+((k>>(2-j))&1);
            ch[k]=make_unique<Ori>(2*N,p);}
        return *ch[k];
    }
};
// Interval for d.R(center).Tn in units of 1/E. Each rounded direction
// entry differs by at most 1/(2E).
inline I proj(const Lab&a,const Ori&o,int d){
    ll c=0,e=a.err;for(int j=0;j<3;++j){c+=ll(o.u[d][j])*a.mid[j];e+=ll(o.au[d][j])*a.wid[j];}
    return {int(fl(c-e,2*E)),int(-fl(-c-e,2*E))};
}
inline int length(const Lab&a,const Ori&o){
    int hi=0,lo=0;
    for(int d=0;d<4;++d){I t=proj(a,o,d);hi=max(hi,ma(t));lo=max({lo,t.l,-t.h});}
    // theta<=sqrt(3)/N. For any vector of fixed norm, its l1 norm is
    // sqrt(3)|v| cos(distance to nearest signed diagonal). The angular
    // distance is 1-Lipschitz. Concavity bounds an increase by the initial
    // sine times theta, also if the best diagonal changes.
    ll rad=cr(3*max(0LL,3*a.norm-sq(lo)));
    return min(a.eu,hi+int((rad+o.N-1)/o.N));
}
struct MS{int fixed,mn,pl,atom;};
constexpr int bit[3]={170,204,240};
void signs(const Lab&a,const Ori&o,int t,MS (&ss)[53]){
    int pos=255,neg=255,namb=0,k0=-1;
    int e=(a.eu+o.N-1)/o.N; // displacement <=sqrt(3)*|v|/N
    for(int k=0;k<3;++k){
        I z=proj(a,o,4+k);bool p=z.l>=e,m=z.h<=-e;
        if(!p&&!m){++namb;k0=k;continue;}
        if(!p){pos&=~bit[k];neg&=bit[k];}
        if(!m){pos&=bit[k];neg&=~bit[k];}
    }
    int id=t%13+(t/13)*26;
    if(namb==0){ss[id]={pos,pos,pos,-1};ss[id+13]={neg,neg,neg,-1};}
    else if(namb==1){
        int z=bit[k0];ss[id]={0,pos&~z,pos&z,3*t+k0};
        ss[id+13]={0,neg&z,neg&~z,3*t+k0};
    }else ss[id]=ss[id+13]={0,0,0,-2};
}
int atom0,minus0,plus0;
int cert(Shape&s,Ori&o){
    const int first[2]={8,0}; // e1 and e3 (lexicographic labels)
    static const int e1=[](){for(int j=0;j<13;++j)if(v[j]==Cube{1,0,0})return j;abort();}();
    int id[2]={e1,0},best[2]={length(s.lab[e1],o),length(s.lab[13],o)};
    if(ll(best[0])*best[1]<=3*sq(E))return 1+13*id[0]+id[1];
    for(int j=0;j<13;++j){
        for(int k=0;k<2;++k){
            if(j==(k?0:e1))continue;int u=length(s.lab[k*13+j],o);
            if(u<best[k]){best[k]=u;id[k]=j;}
        }
        if(ll(best[0])*best[1]<=3*sq(E))return 1+13*id[0]+id[1];
    }
    s.hulls();MS ss[53];ss[52]={255,255,255,-1};
    for(int t=0;t<26;++t)signs(s.lab[t],o,t,ss);
    int neg[78]={},pos[78]={};
    for(int i:s.active){
        auto &r=rules[i];int atom=-1,m[2]={255,255},p[2]={255,255};bool bad=false;
        for(int j=0;j<6;++j){
            MS a=ss[r.a[j]];if(a.atom==-2||(a.atom>=0&&atom>=0&&atom!=a.atom)){bad=true;break;}
            if(a.atom>=0)atom=a.atom;
            m[j/3]&=a.mn;p[j/3]&=a.pl;
            if(!m[j/3]&&!p[j/3]){bad=true;break;}
        }
        if(bad)continue;
        if(atom<0 && m[0]&&m[1])return 170+i;
        if(atom>=0){
            if(m[0]&&m[1])neg[atom]=i+1;
            if(p[0]&&p[1])pos[atom]=i+1;
            if(neg[atom]&&pos[atom]){atom0=atom;minus0=neg[atom]-1;plus0=pos[atom]-1;return 64000;}
        }
    }
    return 0;
}
using Counts=array<ll,8>;Counts totals{},local{};
vector<uint16_t> bytes;int budget;bool show=true;
void walk(Shape&s,Ori&o,int depth){
    int id=o.outside?65000:s.cut?s.cut:cert(s,o);
    if(id){
        ++local[id==65000?0:id==65017?2:id>=65001?1:id==64000?4:id>=170?3:2];
        bytes.push_back(id);
        if(id==64000){bytes.push_back(atom0);bytes.push_back(minus0);bytes.push_back(plus0);}
    }else if(depth>=25||local[5]+local[6]>=budget||(!s.span&&o.N>=2048)){
        ++local[7];bytes.push_back(0);
        if(show){cout<<"GAP";for(auto a:s.raw)cout<<" "<<a.l<<" "<<a.h;
            cout<<" "<<o.N;for(int z:o.c)cout<<" "<<z;cout<<endl;show=false;}
    }else if(ll(3)*W>=ll(o.N)*s.span&&o.N<2048){
        bytes.push_back(65105);++local[6];for(int k=0;k<8;++k)walk(s,o.child(k),depth+1);
    }else if(s.mid>s.raw[s.axis].l&&s.mid<s.raw[s.axis].h){
        bytes.push_back(65100+s.axis);++local[5];
        for(int k=0;k<2;++k)walk(s.child(k),o,depth+1);
    }else{++local[7];bytes.push_back(0);}
}
int main(int argc,char**argv){
    int nv,ng,nr;cin>>nv>>ng>>nr;v.resize(nv);gs.resize(ng);rules.resize(nr);
    for(auto &a:v)for(int &x:a)cin>>x;for(auto &a:gs)for(int &x:a)cin>>x;
    for(auto &r:rules){for(int &x:r.a)cin>>x;for(int &x:r.g)cin>>x;}assert(cin);
    budget=atoi(argv[1]);int seconds=atoi(argv[2]);ofstream file(argv[3],ios::binary);
    auto start=chrono::steady_clock::now();
    vector<int> ends[5]={{0,72,144,216,288},{-288,-216,-144,-72,0,72,144,216,288},
        {0,72,144,216,288},{495,504,540,576,612,648},{432,468,504,540,560}};
    array<unique_ptr<Ori>,8> roots;
    int complete=0,unfinished=0,unvisited=0;
    for(int it=0;it<2560;++it){
        int j=(1597*it+1967)%2560,f=j;Box b;for(int k=4;k>=0;--k){
            int n=ends[k].size()-1,t=f%n;f/=n;b[k]={64*ends[k][t],64*ends[k][t+1]};}
        bytes.clear();local={};
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){
            bytes.assign(8,0);unvisited++;local[7]=8;
        }else{
            Shape s(b);
            for(int k=0;k<8;++k){
                if(!roots[k])roots[k]=make_unique<Ori>(2,Cube{((k>>2)&1)-1,((k>>1)&1)-1,(k&1)-1});
                walk(s,*roots[k],0);
            }
            if(local[7])++unfinished;else ++complete;
        }
        if(it%16==15)for(auto &r:roots)r.reset();
        if(it==0){cout<<"ROOT1967";for(ll x:local)cout<<" "<<x;cout<<endl;}
        assert(8+local[5]+7*local[6]==local[0]+local[1]+local[2]+local[3]+local[4]+local[7]);
        for(int k=0;k<8;++k)totals[k]+=local[k];
        uint32_t n=bytes.size();file.write((char*)&n,4);file.write((char*)bytes.data(),2*n);
    }
    file.close();assert(file);
    cout<<"SHAPES "<<complete<<" "<<unfinished<<" "<<unvisited<<"\nCOUNTS";
    for(ll n:totals)cout<<" "<<n;cout<<endl;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"tree.cpp").write_text(cpp)
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p/"tree.cpp"),"-o",str(p/"tree")],check=True)
    r=subprocess.run([str(p/"tree"),"7000","197",str(p/"cert")],input=tables,capture_output=True,check=True,timeout=223)
    print("SHAPES = completely certified / partly certified / unvisited; COUNTS = chart, KZ, direct, hull, signed split, shape split, octree split, gap.")
    print(r.stdout.decode(),flush=True)
    sha=hashlib.sha256();closed=[];openids=[]
    with (p/"cert").open("rb") as f:
        for it in range(2560):
            j=(1597*it+1967)%2560
            h=f.read(4);n=struct.unpack("<I",h)[0];data=f.read(2*n);assert len(data)==2*n
            sha.update(h+data)
            stream=iter(struct.iter_unpack("<H",data));pending=8;gap=False
            for (v,) in stream:
                assert pending>0
                pending-=1
                if 65100<=v<=65104:pending+=2
                elif v==65105:pending+=8
                elif v==64000:
                    atom,minus,plus=[next(stream)[0] for _ in range(3)]
                    assert atom<78 and max(minus,plus)<len(cat)
                elif v==0:gap=True
                else:assert 1<=v<=169 or 170<=v<170+len(cat) or 65000<=v<=65013 or v in (65016,65017)
            assert pending==0
            (openids if gap else closed).append(j)
        assert not f.read(1)
    print("Parsed all closed-child trees; forest SHA256",sha.hexdigest(),
          "closed shape IDs as 2560-bit little-endian bitset, base85(zlib):",
          base64.b85encode(zlib.compress(sum(1<<j for j in closed).to_bytes(320,"little"),9)).decode())
    for line in r.stdout.decode().splitlines():
        if not line.startswith("GAP "):continue
        vals=list(map(int,line.split()[1:]))
        a,b,c,r,s=[Fraction(vals[i]+vals[i+1],2*576*64) for i in range(0,10,2)]
        N=vals[10];w=2*N;x,y,z=[2*t+1 for t in vals[11:]]
        R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
           (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
           (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
        U=[tuple(Fraction(dot(row,v)) for row in R) for v in ((1,0,0),(a,r,0),(b,r*c,s))]
        from math import lcm
        den=lcm(*(x.denominator for v in U for x in v))
        B=[tuple(int(den*x) for x in v) for v in U]
        g=gcd(*(x for v in B for x in v));B=[tuple(x//g for x in v) for v in B]
        C=[cross(B[i-2],B[i-1]) for i in range(3)]
        D=dot(B[0],C[0]);assert D>0
        def sv(M,T):
            h=min(sum(map(abs,v)) for v in M)
            bounds=[h*max(map(abs,v))//D for v in T]
            return min((sum(abs(dot(n,row)) for row in zip(*M)),n)
                       for n in product(*(range(-b,b+1) for b in bounds)) if n>(0,0,0)),bounds
        (P,n),pb=sv(B,C);(Q,m),qb=sv(C,B)
        print("Exact rational gap-center search:",B,"D,P,Q",D,P,Q,"labels",n,m,"bounds",pb,qb,
              "product",Fraction(P*Q,D),"COUNTEREXAMPLE" if P*Q>3*D else "not a counterexample")
```
