```python
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import tempfile, subprocess, time

@cache
def parts(n,m=14):
    if not n: return ((),)
    return tuple((v,)+z for v in range(min(n,m),0,-1) for z in parts(n-v,v))
P=sum((parts(n) for n in range(15)),())
idx={x:i for i,x in enumerate(P)}
@cache
def dom(x,y):
    return all(sum(x[:r])>=sum(y[:r]) for r in range(1,len(y)+1))
@cache
def cells(x):
    return {(i,j):(v-j-1,sum(u>j for u in x[i+1:])) for i,v in enumerate(x) for j in range(v)}
@cache
def hook(x):
    return Counter((a,l+1) for a,l in cells(x).values())
@cache
def strips(x):
    D={}
    for u in product(*(range((x+(0,))[i+1],v+1) for i,v in enumerate(x))):
        z=tuple(v for v in u if v)
        if z!=x: D.setdefault(sum(x)-sum(z),[]).append(z)
    return D
@cache
def weight(x,z):
    xc,zc=cells(x),cells(z)
    new=xc.keys()-zc.keys()
    rows,cols={i for i,j in new},{j for i,j in new}
    f=hook(x).copy()
    f.subtract(hook(z))
    for i,j in zc:
        if i not in rows or j in cols: continue
        for sh,s in ((zc,1),(xc,-1)):
            a,l=sh[i,j]
            f[a,l+1]+=s
            f[a+1,l]-=s
    return f
def fac(f):
    vv=[(a,b) for (a,b),e in f.items() for _ in range(e)]
    return [len(vv)]+[v for p in vv for v in p]
def classification(x,y,rs):
    if rs: return 0
    if len(x)==len(y): return 1
    w=x[0]
    z=tuple(w-v for v in reversed(x+(0,)*(len(y)-len(x))) if v<w)
    if sum(z)<=12: return 2
    if sum(z)==13 and not (hook(z)-hook(x)): return 3
    return 4
def plan():
    yield [len(P)]
    for n in range(1,15):
        for x in reversed(parts(n)):
            ys=[y for y in parts(n) if dom(x,y)]
            yield [idx[x],n,len(ys)]+fac(Counter({p:e for p,e in hook(x).items() if p[0]==0}))
            for y in ys:
                u=y[1:]
                zs=[z for z in strips(x)[y[0]] if dom(z,u)]
                den=Counter()
                for z in zs: den |= -weight(x,z)
                yield [idx[y],idx[u],len(zs)]+fac(den)
                for z in zs: yield [idx[z]]+fac(weight(x,z)+den)
            for y in ys:
                rs=[r for r in range(1,len(y)) if sum(x[:r])==sum(y[:r])]
                yield [classification(x,y,rs),len(rs)]
                for r in rs:
                    w=x[r-1]
                    a,b=(tuple(v-w for v in z[:r] if v>w) for z in (x,y))
                    rect=Counter((aa,ll+1) for (i,j),(aa,ll) in cells(x).items() if i<r and j<w)
                    yield [idx[a],idx[b],idx[x[r:]],idx[y[r:]]]+fac(rect)

cpp=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using W=int64_t;
struct overflow{};
template<class T>T plusv(T a,T b){T c;if(__builtin_add_overflow(a,b,&c))throw overflow{};return c;}
template<class T>T minusv(T a,T b){T c;if(__builtin_sub_overflow(a,b,&c))throw overflow{};return c;}
W mult(W a,W b){W c;if(__builtin_mul_overflow(a,b,&c))throw overflow{};return c;}
void ck(bool b){if(!b)throw runtime_error("polynomial invariant");}
struct Poly{
    int I=-1,B=-1;vector<W> v;
    Poly(){} Poly(int i,int b):I(i),B(b),v((i+1)*(b+1)){}
    W& at(int i,int b){return v[i*(B+1)+b];}
    W at(int i,int b)const{return v[i*(B+1)+b];}
    void resize(int i,int b){
        if(i==I&&b==B)return;
        Poly h(i,b);
        for(int j=0;j<=min(I,i);j++)
            copy_n(v.begin()+j*(B+1),min(B,b)+1,h.v.begin()+j*(b+1));
        *this=move(h);
    }
    void trim(){
        int i=-1,b=-1;
        for(int j=0;j<=I;j++)for(int s=0;s<=B;s++)if(at(j,s)){i=j;b=max(b,s);}
        resize(i,b);
    }
    void expand(int i,int b){resize(max(i,I),max(b,B));}
    void bin(int a,int b){
        if(I<0)return;
        int i0=I,b0=B;expand(I+a,B+b);
        for(int i=i0;i>=0;i--)for(int s=b0;s>=0;s--)
            at(i+a,s+b)=minusv(at(i+a,s+b),at(i,s));
    }
    void divbin(int a,int b){
        if(I<0)return;
        int i0=I-a,b0=B-b;
        ck(i0>=0&&b0>=0);
        for(int i=0;i<=I;i++)for(int s=0;s<=B;s++){
            W c=at(i,s);
            if(i<=i0&&s<=b0)at(i+a,s+b)=plusv(at(i+a,s+b),c);
            else ck(c==0);
        }
        resize(i0,b0);
    }
    void accum(const Poly& p){
        if(p.I<0)return;
        expand(p.I,p.B);
        for(int i=0;i<=p.I;i++)for(int s=0;s<=p.B;s++)at(i,s)=plusv(at(i,s),p.at(i,s));
    }
    void prodacc(const Poly& p,const Poly& h,int sign){
        if(p.I<0||h.I<0)return;
        expand(p.I+h.I,p.B+h.B);
        for(int j=0;j<=h.I;j++)for(int b=0;b<=h.B;b++){
            W w=mult(h.at(j,b),sign);if(!w)continue;
            for(int i=0;i<=p.I;i++)for(int s=0;s<=p.B;s++)
                at(j+i,b+s)=plusv(at(j+i,b+s),mult(w,p.at(i,s)));
        }
    }
};
using F=vector<pair<int,int>>;
int get(){int i;cin>>i;ck(bool(cin));return i;}
F factors(){
    F f;for(int l=get();l;l--){int a=get(),b=get();ck(a+b>0);f.emplace_back(a,b);}return f;
}
template<class T>bool diffs(T *v,int m){
    for(;m;m--){if(v[0]<0)return false;for(int j=0;j<m-1;j++)v[j]=minusv(v[j+1],v[j]);}
    return true;
}
template<class T>int certify(const Poly& a,int n,int& f1,int& f2){
    int I=a.I,B=a.B;
    vector<vector<T>> sample(n+2);
    for(int k=1;k<=B+n+2;k++){
        vector<T> f(k*I+B+1);
        for(int i=0;i<=I;i++)for(int b=0;b<=B;b++)
            f[k*i+b]=plusv(f[k*i+b],T(a.at(i,b)));
        for(int h=0;h<n;h++){
            T s=0;for(auto&c:f){s=plusv(s,c);c=s;}
            if(s!=0){f1=k;f2=h+1;return 1;}
        }
        for(int d=0;d<(int)f.size();d++)if(f[d]<0){f1=k;f2=d;return 2;}
        if(k>=B+1)sample[k-B-1].swap(f);
    }
    for(int i=0;i<=I;i++){
        for(int s=0;s<=B;s++){
            T line[14];
            for(int j=0;j<n;j++)line[j]=sample[j+2][(B+3+j)*i+s];
            if(!diffs(line,n)){f1=i;f2=s;return 3;}
        }
        if(i==I)break;
        T tri[14][14];
        for(int u=0;u<n;u++)for(int v=0;u+v<n;v++)
            tri[u][v]=sample[u+v][(B+1+u+v)*i+B+u];
        for(int p=0;p<n;p++){
            T line[14];copy_n(tri[0],n-p,line);
            if(!diffs(line,n-p)){f1=i;f2=p;return 4;}
            for(int u=0;u+1<n-p;u++)for(int v=0;u+v+1<n-p;v++)
                tri[u][v]=minusv(tri[u+1][v],tri[u][v]);
        }
    }
    return 0;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int N=get(),last=0,x=-1,y=-1,checks[15]={},cats[5]={},fails=0;
    W mons=0,fin=0,bands=0,gaps=0,wides=0;
    vector<map<int,Poly>> J(N),H(N),A(N);
    Poly one(0,0);one.v[0]=1;J[0][0]=H[0][0]=A[0][0]=one;
    try{
      for(int row=1;row<N;row++){
        x=get();int n=get(),m=get();F c0=factors();
        if(n!=last){
            if(last)cout<<"degree "<<last<<" prefix identities "<<checks[last]<<endl;
            last=n;
        }
        vector<int> ys;
        for(int j=0;j<m;j++){
            y=get();ys.push_back(y);int u=get(),num=get();F den=factors();
            Poly v;
            for(int e=0;e<num;e++){
                int z=get();Poly add=J.at(z).at(u);
                for(auto [a,b]:factors())add.bin(a,b);
                v.accum(add);
            }
            v.trim();ck(v.I>=0);
            for(auto [a,b]:den)v.divbin(a,b);
            Poly h(0,v.B);copy_n(v.v.begin(),v.B+1,h.v.begin());
            h.trim();for(auto [a,b]:c0)h.divbin(a,b);
            H[x][y]=move(h);J[x][y]=move(v);
        }
        A[x]=J[x];
        for(int yy:ys){
            y=yy;Poly& v=A[x].at(y);v.trim();ck(v.I>=0);
            for(const auto &[z,h]:H[y])if(z!=y)A[x].at(z).prodacc(v,h,-1);
            int cat=get(),nr=get();
            for(int i=0;i<nr;i++){
                int a=get(),b=get(),g=get(),d=get();
                Poly test;test.prodacc(A.at(a).at(b),A.at(g).at(d),1);
                for(auto [aa,ll]:factors())test.bin(aa,ll);
                ck(test.I==v.I&&test.B==v.B&&test.v==v.v);checks[n]++;
            }
            if(n!=14)continue;
            cats[cat]++;mons+=count_if(v.v.begin(),v.v.end(),[](W w){return w!=0;});
            if(cat!=4)continue;
            int err=0,f1=0,f2=0;
            try{err=certify<W>(v,n,f1,f2);}
            catch(overflow){wides++;try{err=certify<__int128_t>(v,n,f1,f2);}catch(overflow){err=5;}}
            if(err){if(++fails<=12)cout<<"failed "<<x<<" "<<y<<" code "<<err<<" coordinates "<<f1<<" "<<f2<<endl;}
            else {fin+=v.B+2;bands+=(v.I+1)*(v.B+1);gaps+=v.I;}
        }
        if(n==14&&row%25==0)cout<<"degree 14 cumulative rows through index "<<x<<" direct "<<cats[4]<<" failures "<<fails<<endl;
      }
    }catch(overflow){cout<<"integer overflow in matrix at "<<x<<" "<<y<<endl;return 2;}
     catch(const exception&e){cout<<e.what()<<" at "<<x<<" "<<y<<endl;return 3;}
    cout<<"degree 14 prefix identities "<<checks[14]<<"; categories";
    for(int c:cats)cout<<" "<<c;
    cout<<"; monomials "<<mons<<" finite "<<fin<<" bands "<<bands<<" gaps "<<gaps
        <<" wide "<<wides<<" failures "<<fails<<endl;
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve()
    (w/"calc.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(w/"calc.cpp"),"-o",str(w/"calc")],check=True)
    with (w/"plan").open("w") as f:
        for record in plan(): print(*record,file=f)
    print("plan prepared in",round(time.monotonic()-start,2),"seconds",flush=True)
    with (w/"plan").open() as f:
        ret=subprocess.run([str(w/"calc")],stdin=f)
    print("exit",ret.returncode,"elapsed",round(time.monotonic()-start,2),flush=True)
```

