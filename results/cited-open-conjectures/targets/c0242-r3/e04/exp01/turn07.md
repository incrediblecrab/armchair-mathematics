```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Word=basic_string<unsigned char>;
const U lanes=0x0001000100010001ULL, high=lanes<<15;
bool prime(int p){if(p<2)return false;for(int i=2;i*i<=p;++i)if(p%i==0)return false;return true;}
struct Field {
    int p;
    U pv;
    Field(int p):p(p),pv(lanes*p){}
    U add(U x,U y)const{
        U v=x+y;
        return v-(((v+(high-pv))&high)>>15)*p;
    }
    U sub(U x,U y)const{return add(x,pv-y);}
    U pack(array<int,4> a)const{
        U v=0;
        for(int i=0;i<4;i++){int t=(a[i]%p+p)%p;v|=U(t)<<(16*i);}
        return v;
    }
};
vector<int> binomrow(int r,int p){
    vector<int> inv(r+2,1),b(r+1,1);
    for(int i=2;i<=r+1;i++)inv[i]=p-int(int64_t(p/i)*inv[p%i]%p);
    for(int i=1;i<=r;i++)b[i]=int64_t(b[i-1])*(r-i+1)%p*inv[i]%p;
    return b;
}
vector<U> endpoint(int n,int p,int j){
    Field f(p);int h=n-p;auto b=binomrow(h,p);vector<U>C;
    for(int u=0;u<=h;u++){
        int x=(h-2*u+p)%p;
        int a=int64_t(b[u])*((j==1)?x:1)%p;
        if(u&1)a=-a;
        C.push_back(f.pack({a,int(int64_t(a)*x%p*x%p),0,0}));
    }
    return C;
}
vector<U> central(int n,int p){
    Field f(p);int h=n-2*p,r=h-3;
    auto b=binomrow(r,p);vector<U>C;
    for(int u=0;u<=h;u++){
        array<int,4> a{};
        for(int t=0;t<4;t++)if(u>=t&&u-t<=r)
            a[t]=((u-t)&1)?-b[u-t]:b[u-t];
        C.push_back(f.pack(a));
    }
    return C;
}
vector<U> table(const vector<U>& C,int at,int len,int radix,const Field& f){
    int m=1;for(int i=0;i<len;i++)m*=radix;
    vector<U> T(m);
    for(int i=0,b=1;i<len;i++,b*=radix)for(int k=0;k<b;k++){
        U z=T[k],c=C[at+i];
        if(radix==2)T[k+b]=f.add(z,c);
        else{T[k]=f.sub(z,c);T[k+b]=z;T[k+2*b]=f.add(z,c);}
    }
    return T;
}
U signature(const Word& w,const vector<U>& C,int start,int d,int radix,const Field& f){
    U z=0;
    for(int k=0;k<d;k++){
        int v=int(w[k])-(radix==3);
        if(v==1)z=f.add(z,C[start+k]);
        if(v==-1)z=f.sub(z,C[start+k]);
    }
    return z;
}
uint32_t mix(U v){v^=v>>33;v*=0xff51afd7ed558ccdULL;return uint32_t(v^(v>>33));}
Word digits(int v,int d,int radix){
    Word w;
    for(int k=0;k<d;k++){w.push_back(v%radix);v/=radix;}
    return w;
}
vector<Word> join(const vector<Word>& S,const vector<U>& C,int p,int radix,bool center){
    Field f(p);int old=S.at(0).size(),g=C.size()-old;
    int a=g/2,b=g-a,offset=center?a:0;
    if(g<0||max(a,b)>(radix==2?22:11)||(center&&a!=b))throw runtime_error("unhandled gap");
    auto A=table(C,center?0:old,a,radix,f),B=table(C,center?a+old:old+a,b,radix,f);
    int m=1;while(m<int(A.size()))m*=2;
    vector<int> head(m,-1),link(A.size());int mask=m-1;
    for(int i=0;i<int(A.size());i++){int k=mix(A[i])&mask;link[i]=head[k];head[k]=i;}
    vector<Word> out;
    for(const Word&w:S){
        U t=f.sub(0,signature(w,C,offset,old,radix,f));
        for(int v=0;v<int(B.size());v++){
            U z=f.sub(t,B[v]);
            for(int u=head[mix(z)&mask];u>=0;u=link[u])if(A[u]==z){
                Word x=digits(u,a,radix),y=digits(v,b,radix);
                out.push_back(center?x+w+y:w+x+y);
                if(out.size()>50000)throw runtime_error("state cap, not an exclusion");
            }
        }
    }
    return out;
}
vector<Word> dtemplates(int n,int l){
    vector<Word> A{Word(l,0),Word(l,1)};
    if(!(n&1)){Word w(l,0);for(int i=1;i<l;i+=2)w[i]=2;A.push_back(w);}
    sort(A.begin(),A.end());return A;
}
vector<Word> btemplates(int n,int l){
    vector<Word>A{Word(l,0)};
    if(n&1){Word w(l,0);for(int i=1;i<l;i+=2)w[i]=1;A.push_back(w);}
    sort(A.begin(),A.end());return A;
}
void run(int n){
    // Turn 5 counted exactly |dtemplates| at 6733; verify membership
    // of each distinct word in its complete chain of folded joins.
    auto D=dtemplates(n,n-6733+1);
    for(int p=n-3;p>=6733;p--)if(prime(p)){
        auto C=endpoint(n,p,1-(n&1));
        for(auto&w:D)if(signature(w,C,0,C.size(),3,Field(p)))throw runtime_error("bad D seed");
    }
    for(int p=6732;p>=6521;p--)if(prime(p)){
        D=join(D,endpoint(n,p,1-(n&1)),p,3,false);
    }
    int L=n-6521+1;
    sort(D.begin(),D.end());
    if(D!=dtemplates(n,L))throw runtime_error("extra D endpoints");
    // When D is zero on this prefix, the complementary end-moment
    // equations up to this width depend on no other entries. Hence the
    // binary prefix join from turn 4 applies without assuming global D=0.
    auto B=btemplates(n,n-6581+1);
    for(int p=6580;p>=6521;p--)if(prime(p))
        B=join(B,endpoint(n,p,n&1),p,2,false);
    sort(B.begin(),B.end());
    if(B!=btemplates(n,L))throw runtime_error("extra symmetric end words");
    vector<pair<Word,Word>> E;
    for(auto &d:D){
        if(d==Word(L,1)){for(auto &w:B)E.emplace_back(w,w);}
        else{
            Word l,r;
            for(int x:d){
                if(x==1)throw runtime_error("ambiguous nonzero template");
                l.push_back(x==2);r.push_back(x==0);
            }
            E.emplace_back(l,r);
        }
    }
    cout<<"n "<<n<<" fully reconstructed end width "<<L<<" pairs "<<E.size()<<endl;
    int start=n-2*4079+1;
    // The center equations are homogeneous, allowing independent
    // complementation of the whole center word for its enumeration.
    vector<Word> S{Word(start,0)};
    int peak=1,at=4079,nontrivial=0,minp=4079;
    for(int p=4078;p>=3200;p--)if(prime(p)){
        int h=n-2*p;
        if(h>=L)break;
        for(auto &[l,r]:E){
            int v=l[0]+r[h];
            for(int u=1;u<=h;u++)if(l[u]+r[h-u]!=v)throw runtime_error("nonconstant end sum");
        }
        // The first (h-3)-rd difference of a constant vanishes, and
        // all four shifts do too. This checks RHS=0 even below the
        // center enumeration range for use in the largest-index DFS.
        minp=p;
        if(p<3299)continue;
        S=join(S,central(n,p),p,2,true);
        peak=max(peak,int(S.size()));
        if(S.size()==1&&S[0]==Word(h+1,0))at=p;
        else{nontrivial++;cout<<"  center p "<<p<<" live "<<S.size()<<endl;}
    }
    cout<<"CERT n="<<n<<" zero D for "<<at<<"<=k<n/2; half-blocks modulo complement "
        <<S.size()<<" peak "<<peak<<" nontrivial joins "<<nontrivial
        <<" smallest prime with checked end cancellation "<<minp<<endl;
}
int main(){for(int n:{8247,8252,8253})run(n);}
'''
with TemporaryDirectory() as d:
    f=Path(d)/'check.cpp'
    f.write_text(src)
    exe=Path(d)/'check'
    subprocess.run(['g++','-std=c++17','-O3',str(f),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=275)
```
