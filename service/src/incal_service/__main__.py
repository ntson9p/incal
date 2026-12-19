"""``python -m incal_service`` / ``incal-service``: run the API with Uvicorn.

Configuration comes from ``INCAL_*`` environment variables (README.md).
Uvicorn's access log is off: it would record client addresses and URLs,
and the service logs only problem hash, task, status and timings.

Imports stay inside :func:`main`: worker processes re-import the main
module when they start, and must not load the web stack for nothing.
"""

from __future__ import annotations

import sys


def main() -> int:
    """Start the server; returns the exit code."""
    import logging  # noqa: PLC0415

    import uvicorn  # noqa: PLC0415

    from incal_service.app import create_app  # noqa: PLC0415
    from incal_service.config import ConfigError, Settings  # noqa: PLC0415

    try:
        settings = Settings.from_env()
    except ConfigError as err:
        print(f"incal-service: configuration error: {err}", file=sys.stderr)
        return 2
    logging.basicConfig(
        level=settings.log_level,
        format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    )
    uvicorn.run(
        create_app(settings),
        host=settings.host,
        port=settings.port,
        workers=1,  # one API process; the solver pool is the scaling knob
        access_log=False,
        log_config=None,  # keep the logging configured above
        log_level=settings.log_level.lower(),
        server_header=False,
        proxy_headers=False,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
