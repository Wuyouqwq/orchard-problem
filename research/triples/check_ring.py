"""Homogeneous incidence identities for a quadrilateral with four full corners.

The parameters are indeterminates. No real coordinates or order types
are sampled. Divisions and strict inequalities are justified in ring.md.
"""
from check_pentagon import cross, incidence, variables


def check(value):
    if value:
        raise ArithmeticError(value.z)


def main():
    a,b,c,d,e,f,g = variables(7)
    O=(0,0,1)
    W=(1,0,1)
    N=(0,1,1)
    A=(-a,0,1)
    B=(0,-b,1)
    V=(c,-c*e,c+e)
    V0=(-d,d*e,1+d*e)
    An=(c,-e*(c-b),c)
    Bn=(1+f,0,1)
    Ap=(0,1+g,1)
    Bp=(a-d,d*e,d*e)
    P=e*(c-b)-b*c
    L=a*d*e-d+a
    right=(P,c,c*b)
    left=(d*e,-L,d*e*a)
    for point in (B,V,An):
        check(sum(x*y for x,y in zip(point,right)))
    for point in (A,V0,Bp):
        check(sum(x*y for x,y in zip(point,left)))
    check(incidence(O,V0,V))
    # R,S are on the continuations of the two triangle edges.
    R=cross(cross(A,B),cross(W,V))
    S=cross(cross(An,Bn),cross(O,V))
    R0=cross(cross(Ap,Bp),cross(O,V0))
    S0=cross(cross(A,B),cross(N,V0))
    alpha=a*d*e+b*L
    beta=b*c-a*P
    TA=(-alpha*(1+g),0,a*e*(1+b+g))
    TB=(0,-beta*(1+f),b*(1+a+f))
    check(incidence(R,S,TB))
    check(incidence(R0,S0,TA))
    check(incidence(O,A,TA))
    check(incidence(O,B,TB))
    apex=cross(left,right)
    reduced=((c*d*e+L*P)*(1+g)*(1+f)
             -a*c*e*(1+b+g)*(1+f)-b*d*e*(1+a+f)*(1+g))
    determinant=incidence(TA,TB,apex)
    check(determinant-alpha*beta*reduced)
    print('PASS ring incidence identities, determinant and reduced terms',
          len(determinant.z),len(reduced.z))


if __name__=='__main__':
    main()
