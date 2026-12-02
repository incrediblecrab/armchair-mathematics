```python
import base64, json, zlib
from time import monotonic
from mpmath import iv

n, M, T, B = 262400, 16384, 3200, 144
iv.prec = 5120
cp0 = r"""c$_7b$(0*H3`0{<06K6dD;7WJpN2o=IjOsA0fA4>ANTL)kJk%3o5^RH5&hn~PRpsgX`6Uf{I$iM)y(j-o!@<X(NpohAJ4jXZ#O5dJ9xD19*=#qwOL&o`J%a|>&mNH8142uG0KKh{Jl-zszr=N&U3G=UJ1%~mHXDSn?rec)#uLx)iJEEXO!gD=6S|f-*G8KYMis#ij#cT=h~C|%)))s5ND^uSc%y02brEpy&O_8L1nMv0#*2um7TL@wYb3Ud1=q)YTeQ8!}jlIx#oC*+A-E#@8$YEf1_&nyLcVpRcvzei8!-)u~_TV`~6I1ROA|0mc=_eT*E4x#+on!G#;rN%S|S78!Kn^Rt0=Nl+8^t5$p0YIN)$JiPoIRa)-1CCW}2ac!5iXKWRL6*Y|@Eio-0GisY6L5Q1=I-#F>ZaLRHL*fI`Xgh3PbgkO9=iA4wi0upko;DXZ4UA%?^(NHKvIb8NW<pc!SNCqz(-eMcyP%EeieyLy;SHo-`LCrj+UWQwZh{8TY%QMcxG?WA%%q>^OhAm|^%7G5ua7nW4?V#2*FOd$m*F?t_jHrV)))5=;*A?B5(_grtpHTX+&ZFCBn-(D)UcV|IVtxD|9alX_qj`YO(WPFJLGeh!4qs_Z>A>h3<9;VYfWD@wz!PGz=OV@quUCD`R`NjsMvED0Lkeeb)cooJTS2DwCrW??C3a$5gi!Ef3aE{sE}!yn8XAF+hi9zL<CdlmHjx}B)Sx7gSE7nsm?Gr#m@Z9GE#Crlj}1tJOj(beci4_}1Cpbai4C4}G;f>$v5Q6!{pzR`T@Aht87QmL_%T`ykDeHzdRG}R=;EJx84WZDZbOcf7M%@u<LX=3A?pLo=RZwCgxo<9M_@NOZF#*=z)AQEecTKuFpr5&HLQXB5O8>4c<Rt-z|ra`^{CSv3@q0y;pos~awdzo1}`BRYv~^xNwC#S)2nSJwJoD!`L+cWbbp2wyCj(g(p)m_Z8~Li5lw!-Ir3Ct(&$V)ICLFP)HE@Zj#N?p%VXp=1ej*Gy)lhJzA*p@OxH7qS*mHoc*b_7w5F#9_YsSR1FpOL(5O|TaV>e1EcVGbaw9B_RHI?hS&&bT{0BJsW%Opo|1=)ftGNT3IRd!kLsJ*v(0G~~B*eLdG>qN`TFB<eKoq>CK2S=#{u%sL$Nl{W261cq"""
cp1 = """AAADhjyyANrb0szJsEQuUGWndCMAAAMmYyeI19We3VupUu0LUT3sUgAAAsQDpJZ+y0rWWnwyfhL2Jg6PAAACYw+Ivm1LCOflhjMcdTK/ob8AAAIGtVabtLdEHcfkWwnHcWRddgAAAbFOlQmOtpHHXVph/ekZdPyCAAABZGN7dtsZ6Kp6Yv/aSnwMxEEAAAEgvvHF39jac2ddTQ2Eqn1JnQAAAOaM+IhHylhW1wt4fcR49D6LAAAAtX34hVJD9Fe6vy1UmWc/IzYAAACM6nGNQK32/A5FBfbU4XI6LwAAAGvzvIJkCGVDTCY1mOm+BeZgAAAAUZ/VLx+uRlAD878uu6sGPoMAAAA87zs1PKMhas/5WKq7puEKbAAAACzs1rdJ4K57R5kPd7tgLlnDAAAAILhmJhAG2oMmU7N0YdEFvAQAAAAXjFNNderDX2ParDZi9aCk4gAAABC/8aIhlGk5+pkLf6wvHLDqAAAAC8clAa9pd6rSjjJL2rkaH6wAAAAIMFR7N4qaISqwr6i1C/HBfwAAAAWhZDchcv0bU3jF0+KcWPuVAAAAA9RFSfm8C41SWaRYglCxc6wAAAACk4BLwFuzo3woueggFZBPNAAAAAG2+4C7Jk6IrS9yKjH9AWOnAAAAASEgvgndp+evkwUO8OXfLJ8AAAAAvHISZn8OmMouPhU9FIQCfg=="""
end, x, w = json.loads(zlib.decompress(base64.b85decode(cp0)))
assert end == 11 and len(x) == 26 and w == 12
raw = base64.b64decode(cp1, validate=True)
assert len(raw) == 26*20
y = [int.from_bytes(raw[i:i+20], "big", signed=True) for i in range(0,len(raw),20)]
lo = [(v >> 80)+u for v,u in zip(x,y)]
hi = [-((-(v+w)) >> 80)+u+1 for v,u in zip(x,y)]

def endpoint(raw, upper):
    sign, man, exp, bc = raw
    assert bc >= 0
    v, e = (-man if sign else man), exp+B
    if e >= 0:
        return v << e
    return -((-v) >> -e) if upper else v >> -e

root, base = iv.sqrt(n), iv.exp(-iv.mpf(n))
tail = iv.mpc([0,2],[-1,1])
start = monotonic()
for t in range(28, 65):
    u = iv.pi*t/M
    s = root*iv.mpc(iv.cos(u),iv.sin(u))
    z, si = s*s, iv.mpc(s.real,-s.imag)/n
    a = b = tail
    for j in range(T,0,-1):
        a = 1+z*a/(j*j)
        b = 1+z*b/(j*(j+1))
    old,r,R,F = iv.mpc(1),s*b/a,a,base
    phase = iv.pi*(2*((n*t)%M))/M
    c,d = iv.cos(phase),iv.sin(phase)
    for j in range(1,1041):
        G = F*R
        if j >= 1015:
            w = G-F
            l,h = (2*(c*w.real+d*w.imag))._mpi_
            lo[j-1015] += endpoint(l,False)
            hi[j-1015] += endpoint(h,True)
        if j < 1040:
            g = 1-r*r
            R = R*g
            old,r = r,j*(r*si)/g-old
        F = G
    if monotonic()-start > 49:
        break
assert all(l<=h for l,h in zip(lo,hi))
blob = b"".join(v.to_bytes(20,"big",signed=True) for v in lo)
print("cumulative angles 0..%d; seconds %.1f" % (t,monotonic()-start))
print("checkpoint144", t, max(h-l for l,h in zip(lo,hi)), base64.b64encode(blob).decode())
```
