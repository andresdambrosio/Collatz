"""Filtro automático de ideas para Collatz (ver Ideas/filtro_ideas.md).

Uso:  python3 -m scripts.idea_filter            (ejemplos resueltos + triage computable)
      python3 -m scripts.idea_filter ejemplos
      python3 -m scripts.idea_filter triage
      python3 -m scripts.idea_filter adversarios
"""
from .filtro import Candidata, correr, informe, violados  # noqa: F401
