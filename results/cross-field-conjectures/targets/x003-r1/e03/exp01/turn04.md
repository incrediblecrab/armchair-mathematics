```python
from itertools import product, combinations
from pathlib import Path
import tempfile, subprocess, shutil, hashlib, base64, zlib, os, struct, time
from fractions import Fraction

# A standalone forest constructor. Root and child order are part of the tree
# specification. The binaries are generated only in a private temporary dir.
L = [v for v in product((-1,0,1), repeat=3) if v>(0,0,0)]
L += [tuple(-x for x in v) for v in L]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def diff(x,y): return tuple(a-b for a,b in zip(x,y))
rules=set()
for i in range(13):
    ms=[j for j in range(26) if dot(L[i],L[j])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            rules.update([((i,),m),(m,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)): continue
    ms=[j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
    rules.update((p,m) for m in combinations(ms,2))
rules=sorted(rules)
vec=L.copy()
tests=[]
rows=[]
for P,M in rules:
    gs=[]
    if len(P)==len(M)==2:
        for side,grp in enumerate((P,M)):
            u,v=(L[k] for k in grp)
            gs.extend([(side,u,diff(u,v)),(side,v,diff(v,u))])
    else:
        side=int(len(M)==1)
        n=L[(P,M)[side][0]]
        A=[L[k] for k in (M,P)[side]]
        det=dot(A[0],cross(A[1],A[2]))
        for i in range(3):
            c=cross(A[(i+1)%3],A[(i+2)%3])
            gs.append((side,n,tuple(x*(1 if det>0 else -1) for x in c)))
    g=[]
    for s,u,v in gs:
        for x in (u,v):
            if x not in vec: vec.append(x)
        t=(s,vec.index(u),vec.index(v))
        if t not in tests: tests.append(t)
        g.append(tests.index(t))
    def orth(gr):
        return list(gr)+[26]*(3-len(gr)) if len(gr)>1 else [26]*3
    rows.append(orth(P)+orth(M)+g+[-1]*(4-len(g)))

CPP=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <vector>
#include <chrono>
using namespace std;
using ll=long long;
using Z=__int128_t;
constexpr int E=4096,W=576*4096,O=16*4096, DEP=30;
constexpr ll UNIT=4LL*E*E, TARGET=3*UNIT*UNIT;
struct I {int l,h;};
struct V {I a[3];};
struct Test {int s,u,v;};
struct Rule {int p[3],m[3],g[4];};
vector<array<int,3>> vs; vector<Test> gs; vector<Rule> rules;
int floorq(Z n,ll d){assert(d>0);return int(n>=0?n/d:-((-n+d-1)/d));}
int ceilq(Z n,ll d){return -floorq(-n,d);}
ll rt(Z n,ll d=1){
    if(n<=0)return 0;
    ll x=sqrtl((long double)n/d);
    while(Z(x)*x*d>n)--x;
    while(Z(x+1)*(x+1)*d<=n)++x;
    return x;
}
I quot(ll l,ll h,ll b,ll t){
    assert(l<=h && 0<b && b<=t);
    return {floorq(Z(E)*l,l>=0?t:b),ceilq(Z(E)*h,h>=0?b:t)};
}
pair<ll,ll> times(ll a,ll b,ll c,ll d){
    ll p=a*c,q=a*d,r=b*c,s=b*d;
    return {min(min(p,q),min(r,s)),max(max(p,q),max(r,s))};
}
pair<ll,ll> linear(I a,int n){return minmax(ll(a.l)*n,ll(a.h)*n);}
ll sq(ll a){return a*a;}
unsigned char posmask[3]={170,204,240};
struct LV {int v[3],e[3],av[3],eu;};
struct S {
    array<I,5> raw,bx; int cut=0,axis=0,weight=0;
    LV lab[2][13]; int order[2][13];
    vector<V> bounds[2]; vector<int> active; bool have=false;
    unique_ptr<S> child[2];
    explicit S(array<I,5> raw): raw(raw),bx(raw) {
        I &a=bx[0],&b=bx[1],&c=bx[2],&r=bx[3],&s=bx[4];
        // Contraction only tightens bounds used for witnesses. Children
        // still partition the uncontracted parent, with both faces closed.
        // Floors for lower bounds, ceilings for upper bounds.
        ll w2=sq(W);
        for(int pass=0;pass<3;++pass){
            r.l=max<ll>(r.l,rt(w2-sq(a.h)));
            a.l=max<ll>(a.l,rt(w2-sq(r.h)));
            Z num=Z(sq(s.h))*w2; ll den=w2-sq(c.h);
            ll f=rt(num,den);
            r.h=min<ll>(r.h,f+(Z(f)*f*den<num));
            c.l=max<ll>(c.l,rt(Z(w2)*(sq(r.l)-sq(s.h)),sq(r.l)));
            s.l=max<ll>(s.l,rt(Z(sq(r.l))*den,w2));
            ll bb=max(abs(b.l),abs(b.h));
            s.l=max<ll>(s.l,rt(Z(w2)*(w2-sq(bb))-Z(sq(r.h))*sq(c.h),w2));
            ll bmin=rt(Z(w2)*(w2-sq(s.h))-Z(sq(r.h))*sq(c.h),w2);
            if(b.l>=0)b.l=max<ll>(b.l,bmin);
            else if(b.h<=0)b.h=min<ll>(b.h,-bmin);
            for(I t:bx)if(t.l>t.h){cut=65016;return;}
        }
        if(6LL*s.l>3LL*W && sq(6LL*s.l-3LL*W)>=8*w2){cut=65017;return;}
        if(Z(sq(s.h))*w2<Z(sq(r.l))*(w2-sq(c.h))){cut=65000;return;}
        for(int j=0;j<13;++j){
            V t[2]; image(j,t);
            for(int side=0;side<2;++side){
                LV &h=lab[side][j];ll h2=0;
                for(int k=0;k<3;++k){
                    I x=t[side].a[k]; h.v[k]=x.l+x.h;h.av[k]=abs(h.v[k]);
                    h.e[k]=x.h-x.l;h2+=sq(max(abs(x.l),abs(x.h)));
                }
                if(!side && h2<sq(E)){cut=65001+j;return;}
                ll n=3*h2,u=rt(n);
                h.eu=int(4LL*E*(u+(u*u<n))); order[side][j]=j;
            }
        }
        for(int i=0;i<2;++i)sort(order[i],order[i]+13,[&](int j,int k){
            return make_pair(lab[i][j].eu,j)<make_pair(lab[i][k].eu,k);
        });
        int weights[5]={2,2,2,3,3};
        for(int i=0;i<5;++i){
            int span=weights[i]*(bx[i].h-bx[i].l);
            if(span>weight){weight=span;axis=i;}
        }
    }
    void image(int j,V (&t)[2])const{
        auto [n,m,k]=vs[j]; auto [a,b,c,r,s]=bx;
        auto [al,ah]=linear(a,m);auto [bl,bh]=linear(b,k);
        t[0].a[0]=quot(ll(W)*n+al+bl,ll(W)*n+ah+bh,W,W);
        auto [cl,ch]=linear(c,k);
        auto [yl,yh]=times(ll(W)*m+cl,ll(W)*m+ch,r.l,r.h);
        t[0].a[1]=quot(yl,yh,sq(W),sq(W));
        auto [zl,zh]=linear(s,k);t[0].a[2]=quot(zl,zh,W,W);
        t[1].a[0]={E*n,E*n};
        auto [un,ux]=linear(a,n);
        ll l=ll(W)*m-ux,h=ll(W)*m-un;
        t[1].a[1]=quot(l,h,r.l,r.h);
        auto [el,eh]=times(-h,-l,c.l,c.h);
        auto [bn,bx1]=linear(b,n);
        t[1].a[2]=quot(sq(W)*k-ll(W)*bx1+el,sq(W)*k-ll(W)*bn+eh,ll(W)*s.l,ll(W)*s.h);
    }
    void hulls(){
        if(have)return;
        have=true;
        for(int j=0;j<int(vs.size());++j){V t[2];image(j,t);for(int i=0;i<2;++i)bounds[i].push_back(t[i]);}
        vector<bool> ok;
        for(auto g:gs){
            ll low=0;
            for(int k=0;k<3;++k){
                I a=bounds[g.s][g.u].a[k],b=bounds[g.s][g.v].a[k];
                low+=times(a.l,a.h,b.l,b.h).first;
            }
            ok.push_back(low>=0);
        }
        for(int i=0;i<int(rules.size());++i){
            bool good=true;for(int g:rules[i].g)if(g>=0&&!ok[g])good=false;
            if(good)active.push_back(i);
        }
        for(auto &v:bounds)vector<V>().swap(v);
    }
    int mid()const{return (bx[axis].l+bx[axis].h)/2;}
    S* split(int side){
        if(!child[side]){
            auto b=raw;int m=mid();
            assert(b[axis].l<m && m<b[axis].h);
            if(side)b[axis].l=m;else b[axis].h=m;
            child[side]=make_unique<S>(b);
        }
        return child[side].get();
    }
};
struct Q {
    array<I,3> b; int axis=0,width=0;bool outside=false;
    alignas(32) int v[3][8]={},e[3][8]={},mag[3][8]={};
    unique_ptr<Q> child[2];
    explicit Q(array<I,3> a):b(a){
        int sum=0;
        for(int i=0;i<3;++i){
            int u=max({0,a[i].l,-a[i].h});sum+=u;
            if(sq(O+u)>2*sq(O))outside=true;
            if(a[i].h-a[i].l>width){axis=i;width=a[i].h-a[i].l;}
        }
        if(sum>O)outside=true;if(outside)return;
        ll w=4*sq(O),h=2LL*O;
        int lo[3][7],hi[3][7];
        for(auto &row:lo)fill(row,row+7,2*E);
        for(auto &row:hi)fill(row,row+7,-2*E);
        for(int u=0;u<27;++u){
            ll p[3],f[3];int v=u;
            for(int j=0;j<3;++j){
                ll l=b[j].l,r=b[j].h;int k=v%3;v/=3;
                p[j]=2*l+(r-l)*k;f[j]=4*(k==0?l*l:k==1?l*r:r*r);
            }
            auto [x,y,z]=p;auto [X,Y,Z0]=f;
            ll H=w+X+Y+Z0;assert(H>0);
            ll M[3][3]={{w+X-Y-Z0,2*(x*y-h*z),2*(x*z+h*y)},
                         {2*(x*y+h*z),w-X+Y-Z0,2*(y*z-h*x)},
                         {2*(x*z-h*y),2*(y*z+h*x),w-X-Y+Z0}};
            for(int j=0;j<3;++j)for(int d=0;d<7;++d){
                ll n=E*(d>=4?M[d-4][j]:M[0][j]+(d&2?1:-1)*M[1][j]+(d&1?1:-1)*M[2][j]);
                ll q=n/H,rem=n%H;
                lo[j][d]=min<ll>(lo[j][d],q-(rem<0));
                hi[j][d]=max<ll>(hi[j][d],q+(rem>0));
            }
        }
        for(int j=0;j<3;++j)for(int d=0;d<7;++d){
            this->v[j][d]=lo[j][d]+hi[j][d];e[j][d]=hi[j][d]-lo[j][d];
            mag[j][d]=abs(this->v[j][d])+e[j][d];
        }
    }
    Q* split(int side){
        if(!child[side]){
            auto a=b;int m=(a[axis].l+a[axis].h)/2;
            assert(a[axis].l<m && m<a[axis].h);
            if(side)a[axis].l=m;else a[axis].h=m;
            child[side]=make_unique<Q>(a);
        }
        return child[side].get();
    }
};
int bound(const LV &a,const Q &q,unsigned char &pos,unsigned char &neg){
    alignas(32) int u[8],e[8];
    // On the root |dir'R_j|<=2 and all label coordinate endpoints used
    // here have magnitude <4. Even 3*(4E)*(8E) < 2^31 at E=4096.
    for(int k=0;k<8;++k){
        u[k]=0;e[k]=0;
        for(int j=0;j<3;++j){
            u[k]+=a.v[j]*q.v[j][k];
            e[k]+=a.e[j]*q.mag[j][k]+a.av[j]*q.e[j][k];
        }
    }
    int norm=0;for(int k=0;k<4;++k)norm=max(norm,abs(u[k])+e[k]);
    pos=neg=255;
    for(int j=0;j<3;++j){
        int k=j+4;
        if(u[k]<e[k]){pos&=~posmask[j];neg&=posmask[j];}
        if(-u[k]<e[k]){pos&=posmask[j];neg&=~posmask[j];}
    }
    return min(norm,a.eu);
}
int certify(S &s,Q &q){
    unsigned char mask[2][27];
    mask[0][26]=mask[1][26]=255;
    int best[2]={INT32_MAX,INT32_MAX},id[2]={};
    for(int k=0;k<13;++k){
        for(int side=0;side<2;++side){
            int j=s.order[side][k];
            int b=bound(s.lab[side][j],q,mask[side][j],mask[side][13+j]);
            if(b<best[side]){best[side]=b;id[side]=j;}
        }
        if(ll(best[0])*best[1]<=TARGET)return 1+13*id[0]+id[1];
    }
    s.hulls();
    for(int i:s.active){
        auto &r=rules[i];
        if((mask[0][r.p[0]]&mask[0][r.p[1]]&mask[0][r.p[2]]) &&
           (mask[1][r.m[0]]&mask[1][r.m[1]]&mask[1][r.m[2]]))return 170+i;
    }
    return 0;
}
struct Stat{ll n=0,kz=0,d=0,h=0,og=0,gap=0;int depth=0;};
Stat st; ofstream tree;bool emit; int first=-1,last=-1,cap; ll gapShown=0;
void write16(int n){if(emit){tree.put(n&255);tree.put((n>>8)&255);}}
void walk(S &s,Q &q,int lev){
    ++st.n;st.depth=max(st.depth,lev);
    if(q.outside){++st.og;write16(65018);return;}
    if(s.cut){if(s.cut==65017)++st.d;else ++st.kz;write16(s.cut);return;}
    int id=certify(s,q);
    if(id){if(id<170)++st.d;else ++st.h;write16(id);return;}
    if(lev==cap){
        ++st.gap;write16(0);
        if(!gapShown++){
            cout<<"GAP";for(auto a:s.raw)cout<<" "<<a.l<<" "<<a.h;
            for(auto a:q.b)cout<<" "<<a.l<<" "<<a.h;
            cout<<endl;
        }
        return;
    }
    if(ll(q.width)*6*W>=ll(s.weight)*O && q.width>=2){
        write16(65105+q.axis);
        walk(s,*q.split(0),lev+1);walk(s,*q.split(1),lev+1);
    }else{
        assert(s.weight>0);
        write16(65100+s.axis);
        walk(*s.split(0),q,lev+1);walk(*s.split(1),q,lev+1);
    }
}
int main(int argc,char **argv){
    int nv,ng,nr;cin>>nv>>ng>>nr;vs.resize(nv);gs.resize(ng);rules.resize(nr);
    for(auto &v:vs)for(auto &x:v)cin>>x;
    for(auto &g:gs)cin>>g.s>>g.u>>g.v;
    for(auto &r:rules){for(auto &j:r.p)cin>>j;for(auto &j:r.m)cin>>j;for(auto &j:r.g)cin>>j;}
    assert(cin && argc==6);
    int shard=atoi(argv[1]),stride=atoi(argv[2]);cap=atoi(argv[3]);
    int seconds=atoi(argv[4]);emit=string(argv[5])!="-";
    if(emit)tree.open(argv[5],ios::binary);
    vector<unique_ptr<Q>> roots;
    for(int i=-8;i<8;++i)for(int j=-8;j<8;++j)for(int k=-8;k<8;++k){
        array<I,3>b;int ijk[]={i,j,k};
        for(int t=0;t<3;++t)b[t]={ijk[t]*(O/16),(ijk[t]+1)*(O/16)};
        roots.push_back(make_unique<Q>(b));
    }
    vector<int> en[5]={{0,72,144,216,288},{-288,-216,-144,-72,0,72,144,216,288},
        {0,72,144,216,288},{495,504,540,576,612,648},{432,468,504,540,560}};
    int done=0;auto start=chrono::steady_clock::now();
    for(int ix=shard;ix<2560;ix+=stride){
        int f=ix;array<I,5> r;
        for(int i=4;i>=0;--i){int n=en[i].size()-1,k=f%n;f/=n;r[i]={en[i][k]*(W/576),en[i][k+1]*(W/576)};}
        S s(r);
        for(auto &q:roots)walk(s,*q,0);
        if(first<0)first=ix;last=ix;++done;
        // Limit cache lifetime; never prune a mathematical branch for memory.
        if(done%8==0)for(auto &q:roots){q->child[0].reset();q->child[1].reset();}
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
    }
    if(emit){tree.close();assert(tree);}
    cout<<"RESULT "<<first<<" "<<last<<" "<<done<<" "<<st.n<<" "<<st.kz<<" "<<st.d<<" "<<st.h<<" "<<st.og<<" "<<st.gap<<" "<<st.depth<<endl;
}
'''
assert len(L)==26 and len(rules)==976
tables=(f"{len(vec)} {len(tests)} {len(rows)}\n"+
        "\n".join(" ".join(map(str,row)) for tab in (vec,tests,rows) for row in tab)+"\n")
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler, "No native compiler: no native-tree results."
with tempfile.TemporaryDirectory(prefix="replay4-") as tmp:
    path=Path(tmp)
    (path/"tree.cpp").write_text(CPP)
    subprocess.run([compiler,"-std=c++17","-O3","-march=native","-fwrapv",str(path/"tree.cpp"),"-o",str(path/"tree")],check=True)
    # First publish a portable, fully serialized test shard, then attempt the
    # whole forest. Identical root order and deterministic rules on every run.
    def run(shard,stride,depth,seconds,artifact=False):
        dest=path/"tree.u16"
        r=subprocess.run([str(path/"tree"),str(shard),str(stride),str(depth),str(seconds),str(dest) if artifact else "-"],
                         input=tables,text=True,capture_output=True,check=True,timeout=seconds+35)
        print("shard/stride/depth",shard,stride,depth,r.stdout.strip(),flush=True)
        for line in r.stdout.splitlines():
            if line.startswith("GAP "):
                ends=list(map(int,line.split()[1:]))
                mid=[Fraction(ends[i]+ends[i+1],2*(576*4096 if i<10 else 16*4096)) for i in range(0,16,2)]
                search_center(mid)
        if artifact:
            raw=dest.read_bytes()
            # Check every split recursively consumes exactly two children. Trees
            # are concatenated for 4096 root cubes per processed shape.
            nums=[x[0] for x in struct.iter_unpack("<H",raw)]
            pos=roots=0
            while pos<len(nums):
                todo=1
                while todo:
                    v=nums[pos];pos+=1
                    if 65100<=v<=65107: todo+=1
                    else:
                        assert v==0 or 1<=v<=169 or 170<=v<170+len(rules) or 65000<=v<=65013 or v in (65016,65017,65018)
                        todo-=1
                roots+=1
            assert roots==4096*int(r.stdout.split("RESULT ")[1].split()[2])
            packed=zlib.compress(raw,9)
            print("Serialized forest",roots,"roots;",len(raw),"bytes;",len(packed),"compressed; SHA256",hashlib.sha256(raw).hexdigest())
            if len(packed)<12500:
                print("TREE base85(zlib(u16le))",base64.b85encode(packed).decode())
    def search_center(v):
        import math
        a,b,c,r,s,x,y,z=v
        H=1+x*x+y*y+z*z
        R=((1+x*x-y*y-z*z,2*(x*y-z),2*(x*z+y)),
           (2*(x*y+z),1-x*x+y*y-z*z,2*(y*z-x)),
           (2*(x*z-y),2*(y*z+x),1-x*x-y*y+z*z))
        A=[tuple(dot(row,col)/H for row in R) for col in ((1,0,0),(a,r,0),(b,r*c,s))]
        d=math.lcm(*(t.denominator for col in A for t in col))
        B=[tuple(int(t*d) for t in col) for col in A]
        C=[cross(B[(k+1)%3],B[(k+2)%3]) for k in range(3)]
        det=dot(B[0],C[0]);assert det>0
        def sv(M,N):
            U=min(sum(map(abs,col)) for col in M)
            bb=[U*max(map(abs,col))//det for col in N]
            return min((sum(abs(dot(n,row)) for row in zip(*M)),n) for n in product(*(range(-u,u+1) for u in bb)) if n>(0,0,0)),bb
        (P,n),pbox=sv(B,C);(Q,m),qbox=sv(C,B)
        print("Gap midpoint: B columns, det, minima, labels, label bounds, product:",B,det,(P,Q),(n,m),pbox,qbox,Fraction(P*Q,det))
    run(2559,2560,18,18,True)
    run(0,1,22,186)
```
