```python
from pathlib import Path
import subprocess

wd = Path("/tmp/ten_cell_04va8jkl")
# First necessary cut of the lift, valid on the full positive support.
# H_ij=(S_+)_ij/sqrt(w_i w_j), d_i=sum_{j~i}w_j. Stationarity gives
# sum_j w_j H_ij^2 = sum_{j~i} w_j H_ij = p. Since S_+^2 <= rho S_+
# and rho <= 2/3 (weighted Wilf), H_ii >= p/rho. Cauchy on N(i)
# gives p >= p^2/d_i + w_i p^2/rho^2. A crossing thus requires
# d_i > 4/[9(1-w_i)] >= (4/9)(1+w_i) at every vertex.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
using namespace std;
using I=int64_t;using W=__int128_t;using U=uint64_t;
struct Record{U id; I z[10];};
int main(){
    ifstream in("res10.bin",ios::binary);
    ofstream out("degree_survivors.bin",ios::binary),cert("degree_cert.bin",ios::binary);
    assert(in && out && cert);
    U id;int yes=0,no=0,maxpiv=0;Record first{};
    while(in.read((char*)&id,8)){
        int M[10][10]={};
        for(int j=1,k=0;j<10;j++)for(int i=0;i<j;i++,k++)
            M[i][j]=M[j][i]=((id>>k)&1)?14:5;
        for(int i=0;i<10;i++)M[i][i]=1;
        // Exact packing LP: max sum z, M z <= 1, z >= 0.
        // If sum z >= 1/9, then z is a certificate since M=9A-4I+5J.
        I a[11][11]={},den=1;int b[10],v[10];
        for(int i=0;i<10;i++){
            b[i]=10+i;v[i]=i;a[10][i]=-1;a[i][10]=1;
            for(int j=0;j<10;j++)a[i][j]=M[i][j];
        }
        int piv=0;
        while(9*(W)a[10][10]<den){
            int s=-1,r=-1;
            for(int j=0;j<10;j++)if(a[10][j]<0&&(s==-1||v[j]<v[s]))s=j;
            if(s==-1)break;
            for(int i=0;i<10;i++)if(a[i][s]>0){
                if(r<0){r=i;continue;}
                W d=(W)a[i][10]*a[r][s]-(W)a[r][10]*a[i][s];
                if(d<0||(d==0&&b[i]<b[r]))r=i;
            }
            assert(r>=0);
            I q=a[r][s];
            for(int i=0;i<=10;i++)if(i!=r){
                I e=a[i][s];
                for(int j=0;j<=10;j++)if(j!=s){
                    W num=(W)q*a[i][j]-(W)e*a[r][j];
                    a[i][j]=(I)(num/den);
                }
                a[i][s]=-e;
            }
            a[r][s]=den;den=q;swap(b[r],v[s]);piv++;
        }
        maxpiv=max(maxpiv,piv);
        if(9*(W)a[10][10]>=den){
            Record rec{};rec.id=id;
            for(int i=0;i<10;i++)if(b[i]<10)rec.z[b[i]]=a[i][10];
            I g=0;for(I x:rec.z){assert(x>=0);g=gcd(g,x);}assert(g>0);
            for(I& x:rec.z)x/=g;
            I t=accumulate(rec.z,rec.z+10,I(0));
            for(int j=0;j<10;j++){
                W h=0;for(int i=0;i<10;i++)h+=(W)M[j][i]*rec.z[i];
                assert(h<=9*(W)t);
            }
            if(!no)first=rec;
            cert.write((char*)&rec,sizeof rec);no++;
        }else{out.write((char*)&id,8);yes++;}
    }
    cout<<"degree cut certified "<<no<<" remaining "<<yes<<" max pivots "<<maxpiv<<"\n";
    if(no){cout<<"first id "<<first.id<<" z";for(I x:first.z)cout<<" "<<x;cout<<"\n";}
    assert(no+yes==659633);
}
'''
(wd/"degree.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","degree.cpp","-o","degree"],cwd=wd,check=True)
subprocess.run(["./degree"],cwd=wd,check=True,timeout=260)
```
