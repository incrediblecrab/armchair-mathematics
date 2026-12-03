```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# A bounded-deviation walk gives a positive certificate. Track its exact finite
# orbit, so a period proves coverage for infinitely many h without extrapolation.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
constexpr int B=9;
constexpr U clip=(1u<<(2*B+1))-1;
struct Mat { array<U,9> a{}; };
using Tile=array<int,4>;
vector<Tile> tiles;
map<Tile,int> id;
Mat m[495][3];
L em[495][3];
int trn[495][4];
U cv[512][32], rev12[8192], rev5[32];
inline U mul(U a,U b) {
    U v=0;
    if(a) for(;b;b&=b-1) v|=a<<__builtin_ctz(b);
    return v;
}
Mat append(const Mat& a,const Mat& b) {
    Mat c;
    for(int u=0;u<3;u++) for(int v=0;v<3;v++)
        c.a[3*u+v]=cv[a.a[3*u]][b.a[v]]|cv[a.a[3*u+1]][b.a[3+v]]|
                   cv[a.a[3*u+2]][b.a[6+v]];
    return c;
}
Mat step(const Mat& a,const Mat& p) {
    Mat c;
    for(int u=0;u<3;u++) for(int v=0;v<3;v++)
        c.a[3*u+v]=((mul(a.a[3*u],p.a[v])|mul(a.a[3*u+1],p.a[3+v])|
                     mul(a.a[3*u+2],p.a[6+v]))>>6)&clip;
    return c;
}
struct Orbit {
    vector<L> env; int pre,per;
    int at(int h) const {return h<pre?h:pre+(h-pre)%per;}
};
int longest=0, largestPeriod=0;
Orbit orbit(const Mat& p,int eps) {
    Mat f;
    f.a[0]=f.a[4]=f.a[8]=1u<<B;
    vector<Mat> seen;
    Orbit o;
    while(true) {
        int n=seen.size(), t=n-1;
        while(t>=0 && seen[t].a!=f.a) --t;
        if(t>=0) {
            o.pre=t; o.per=n-t;
            longest=max(longest,n); largestPeriod=max(largestPeriod,n-t);
            return o;
        }
        seen.push_back(f);
        L env=0;
        for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
            U bits=(f.a[3*v+u]>>(B+3-eps-4))&31;
            env|=L(rev5[bits])<<(5*(3*u+v));
        }
        o.env.push_back(env);
        f=step(f,p);
    }
}
const vector<int> emptyvec;
unordered_map<L,vector<int>> memo;
const vector<int>* holes(L x) {
    if(x&1) return &emptyvec;
    auto h=memo.try_emplace(x);
    if(h.second) {
        auto& v=h.first->second;
        for(int e=0;e<495;e++) if(!(x&em[e][0])) v.push_back(e);
    }
    return &h.first->second;
}
int main() {
    for(int a=0;a<9;a++) for(int b=a;b<9;b++) for(int c=b;c<9;c++) for(int e=c;e<9;e++) {
        Tile z={a,b,c,e};id[z]=tiles.size();tiles.push_back(z);
    }
    for(int i=0;i<495;i++) {
        Tile z=tiles[i];
        for(int s=0;s<4;s++) {
            Tile v=z;
            for(int& j:v) j=3*((1+(s&1))*(j/3)%3)+((1+(s>>1))*(j%3)%3);
            sort(v.begin(),v.end());trn[i][s]=id.at(v);
        }
        for(int s=0;s<16;s++) {
            int a=0,b=0,j=__builtin_popcount(s);
            for(int k=0;k<4;k++) if(s>>k&1){a+=z[k]/3;b+=z[k]%3;}
            for(int w=0;w<3;w++) {
                int cell=3*((15-a-w)%3)+b%3;
                m[i][w].a[cell]|=1u<<j;
                em[i][w]|=L(1)<<(5*cell+j);
            }
        }
    }
    for(U i=0;i<512;i++) for(U j=0;j<32;j++) cv[i][j]=mul(i,j);
    for(U i=1;i<8192;i++) rev12[i]=(rev12[i/2]>>1)|((i&1)<<12);
    for(U i=1;i<32;i++) rev5[i]=(rev5[i/2]>>1)|((i&1)<<4);
    L triples=0, quick=0, missAny=0, miss2=0,miss3=0, joint=0,joint2=0,joint3=0;
    map<int,L> firstH;
    int examples=0;
    for(int a=0;a<495;a++) for(int b=0;b<495;b++) {
        int ties[8],nt=0; bool canon=true;
        for(int s=0;s<8;s++){
            int aa=trn[a][s&3],bb=trn[b][(s>>1)&3];
            if(aa<a || (aa==a && bb<b)){canon=false;break;}
            if(aa==a && bb==b) ties[nt++]=((s>>2)&1)+2*(s&1);
        }
        if(!canon) continue;
        Mat ab=append(m[a][0],m[b][0]), ab1[3][3];
        bool made=false;
        for(int c=0;c<495;c++){
            int stab=0;
            for(int j=0;j<nt;j++){
                int cc=trn[c][ties[j]];
                if(cc<c){stab=0;break;} stab+=(cc==c);
            }
            if(!stab) continue;
            int wt=8/stab; triples+=wt;
            Mat p=append(ab,m[c][0]);
            if((p.a[0]>>6)&1) {
                bool ok=false;
                for(int i=0;i<3;i++) ok|=bool(p.a[i]&(rev12[p.a[3*i]]<<3));
                if(ok){quick+=wt;continue;}
            }
            Orbit o=orbit(p,0);
            vector<const vector<int>*> hs(o.env.size(),nullptr);
            int end=max(2,o.pre)+lcm(3,o.per);
            array<bool,495> ever{}; int n=0;
            for(int h=2;h<end;h++) if(h%3!=1) {
                int t=o.at(h);
                if(hs[t]) continue;
                hs[t]=holes(o.env[t]);
                for(int e:*hs[t]) if(!ever[e]) {ever[e]=true;n++;}
            }
            miss2+=wt*hs[o.at(2)]->size(); miss3+=wt*hs[o.at(3)]->size();
            if(n==0) continue;
            missAny+=wt*n;
            if(!made){
                for(int x=0;x<3;x++)for(int y=0;y<3;y++)ab1[x][y]=append(m[a][x],m[b][y]);
                made=true;
            }
            for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
                Orbit k=orbit(append(ab1[x][y],m[c][z]),1);
                int stop=max({2,o.pre,k.pre})+lcm(3,lcm(o.per,k.per));
                array<unsigned char,495> failed{};
                for(int h=2;h<stop;h++) if(h%3!=1) {
                    L env=k.env[k.at(h)];
                    for(int e:*hs[o.at(h)]) for(int w=0;w<3;w++) if(!(em[e][w]&env)){
                        if(h==2) joint2+=wt;
                        if(h==3) joint3+=wt;
                        if(failed[e]>>w&1) continue;
                        failed[e]|=1<<w; joint+=wt; firstH[h]+=wt;
                        if(examples++<5) {
                            cout<<"bounded-walk hole h="<<h<<" tiles";
                            for(int i:{a,b,c,e}){cout<<" (";for(int j:tiles[i])cout<<j;cout<<")";}
                            cout<<" marker "<<x<<y<<z<<w<<'\n';
                        }
                    }
                }
            }
        }
    }
    assert(triples==495LL*495*495 && miss2==519677 && joint2==0);
    cout<<"band "<<B<<"; triples "<<triples<<"; quick all-h certificates "<<quick<<'\n';
    cout<<"unmarked holes at h=2, h=3, or any admissible h: "<<miss2<<" "<<miss3<<" "<<missAny<<'\n';
    cout<<"total marked templates "<<triples*495*81<<"; jointly uncertified at h=2, h=3, or any admissible h: "
        <<joint2<<" "<<joint3<<" "<<joint<<'\n';
    cout<<"first uncertified h histogram:";for(auto [h,n]:firstH)cout<<" "<<h<<":"<<n;
    cout<<"\nmaximum distinct profiles per orbit "<<longest<<"; maximum period "<<largestPeriod<<'\n';
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    (p / "walk.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "walk.cpp"), "-o", str(p / "walk")], check=True)
    subprocess.run([str(p / "walk")], check=True)
```
